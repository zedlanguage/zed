//! Published primitive and schedule vectors and a pinned-certificate TLS 1.3 wire exchange.
#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_codegen::COMPILER_SYMBOL_DENYLIST;
use zed_driver::{
    BuildConfig, OracleConfig, PackageConfig, build_workspace_aot, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};

type Res<T> = Result<T, Box<dyn Error>>;

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl Fixture {
    fn new() -> Res<Self> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../build")
            .join(format!(
                "tls13-{}-{}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir(&dir)?;
        let this = Self(dir);
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib");
        for file in [
            "zed.manifest",
            "crypto.zed",
            "crypto/aead.zed",
            "crypto/x25519.zed",
            "net/tls13.zed",
            "net/tls13/hello.zed",
            "net/tls13/handshake.zed",
            "net/tls13/signature.zed",
            "net/tls13/x509.zed",
        ] {
            let dst = this.0.join(file);
            fs::create_dir_all(dst.parent().ok_or("missing fixture directory")?)?;
            fs::copy(root.join(file), dst)?;
        }
        Ok(this)
    }
}

fn parity(tag: &str, program: &str) -> Res<()> {
    let dir = Fixture::new()?;
    let entry = dir.0.join("entry.zed");
    fs::write(&entry, format!("{program}\n{FIXTURE_BYTES}"))?;
    let workspace = load_workspace_from_file(&entry, &PackageConfig::default())?;
    assert!(!workspace.has_errors(), "{:?}", workspace.diagnostics);
    let src = link_workspace_to_source(&workspace);
    let rep = verify_differential(tag, &src, &OracleConfig::default())?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        ["int:1"; 4]
    );

    assert!(rep.aot_size_bytes < 1_000_000);
    let exe = dir.0.join("audit");
    let audited = build_workspace_aot(&entry, PackageConfig::default(), &BuildConfig::new(&exe))?;
    assert!(audited.binary.stripped);
    assert!(audited.binary.size_bytes < 1_000_000);
    let bytes = fs::read(exe)?;
    assert!(bytes.len() < 1_000_000);
    let elf = inspect_elf64(&bytes)?;
    for name in elf
        .defined
        .iter()
        .map(|s| &s.name)
        .chain(elf.undefined.iter())
    {
        let lower = name.to_ascii_lowercase();
        assert!(
            COMPILER_SYMBOL_DENYLIST
                .iter()
                .all(|bad| !lower.contains(bad)),
            "{name}"
        );
    }
    eprintln!(
        "{tag} four-way={} ELF={} B, audited={} B",
        rep.kernel_canonical,
        rep.aot_size_bytes,
        bytes.len()
    );
    Ok(())
}

const FIXTURE_BYTES: &str = r#"
// Store fixture octets as packed constants in the standalone executable.
fixture_bytes(word: int, width: int) -> [int] = for i in 0..<width {
    local shift = 8 * (width - i - 1);
    bitAnd(shr(word,if shift < 0 { 0 } else { shift }),255)
};
"#;

fn octets(hex: &str) -> Res<String> {
    let text: String = hex.split_whitespace().collect();
    if text.is_empty() {
        return Ok("[]".into());
    }
    if !text.len().is_multiple_of(2) || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("invalid fixture hex".into());
    }
    Ok(format!("fixture_bytes(0x{text},{})", text.len() / 2))
}

#[test]
fn certificate_authenticated_wire_exchange() -> Res<()> {
    let mut src = String::from(
        r#"
import net.tls13.signature.{pss_hash,pss_mask,pss_low_bits,rsa_integer,rsa_bytes};
import libzed.math.num.{pow_mod};
import net.tls13.handshake.{TlsTraffic, TlsServerFlight, tls_server_signing_input, tls_hello_record, tls_negotiate, tls_server_flight, tls_client_finish, tls_server_finish};
import net.tls13.{TlsNetCap, tls_session_init, tls_seal, tls_open, tls_sha256};
"#,
    );
    for (name, hex) in PUBLIC_FIXTURE {
        src.push_str(&format!(
            "{name}() -> [int] = rsa_bytes(0x{hex},{});\n",
            hex.len() / 2
        ));
    }
    src.push_str(&format!(
        "test_n() -> int = {TEST_MODULUS};\ntest_d() -> int = {TEST_EXPONENT};\n"
    ));
    src.push_str(r#"
empty() -> [int] = [];
// Deterministic RFC 8017 signer for the public test key and salt.
sign_fixture(input: [int]) -> [int] {
    local salt = for i in 0..<32 { i };
    local h = pss_hash(input,salt);
    local db = shl(1,256) + rsa_integer(salt,0,32);
    local masked = pss_low_bits(bitXor(db,pss_mask(223,h)),223);
    local em = shl(masked,264) + shl(rsa_integer(h,0,32),8) + 188;
    local sig = pow_mod(em,test_d(),test_n()) else (#divByZero | #negativeExponent) -> 0;
    rsa_bytes(sig,256)
}
cap() -> TlsNetCap = { can_send: true, can_recv: true, peer_bound: true };
flip(b: [int], offset: int) -> [int] = b.set(offset,bitXor(b[offset] else #outOfBounds -> 0,1)) else #outOfBounds -> empty();
send(t: TlsTraffic, pt: [int]) -> [int] {
    local enc = tls_seal(t.state,cap(),t.write_key,t.write_iv,[23],pt)
        else (#capabilityDenied | #tlsSeqOverflow | #tlsRecordOverflow) -> ({ session: t.state, record: [] });
    enc.record
}
receive(t: TlsTraffic, enc: [int]) -> [int] {
    match tls_open(t.state,cap(),t.read_key,t.read_iv,[23],enc) {
        (#capabilityDenied | #tlsTruncated | #tlsInvalidContentType | #tlsInvalidVersion | #tlsRecordOverflow | #tlsEmptyRecord | #tlsSeqOverflow | #tlsBadRecordMac) -> [],
        opened -> opened.plaintext
    }
}
exchange(c: TlsTraffic, s: TlsTraffic) -> bool {
    local cw = send(c,[112,105,110,103]); local sw = send(s,[112,111,110,103]);
    cw == client_record() && sw == server_record() && receive(s,cw) == [112,105,110,103] && receive(c,sw) == [112,111,110,103]
        && receive(s,flip(cw,5)).len() == 0 && receive(s,flip(cw,cw.len() - 1)).len() == 0 && receive(s,flip(cw,2)).len() == 0
}
peer_scalar(role: int) -> [int] = for i in 0..<32 { 32 * role + i };
main() -> int {
    local hellos = for role in 0..<2 {
        local key = peer_scalar(role);
        tls_hello_record(role == 1,key,[],key) else #tlsIllegalParameter -> empty()
    };
    local peers = for role in 0..<2 {
        local key = peer_scalar(role);
        tls_negotiate(hellos[0] else #outOfBounds -> empty(),hellos[1] else #outOfBounds -> empty(),key,role == 1)
            else #tlsIllegalParameter -> tls_session_init()
    };
    local c = peers[0] else #outOfBounds -> tls_session_init();
    local s = peers[1] else #outOfBounds -> tls_session_init();
    local cap = cap();
    local signing = tls_server_signing_input(s,der()) else #tlsHandshakeFailure -> empty();
    local sig = sign_fixture(signing);
    local sf: TlsServerFlight = tls_server_flight(cap,s,der(),sig) else #tlsHandshakeFailure -> ({ pending: s, record: [] });
    local invalid = sf.record.slice(0,sf.record.len() - 18).concat(bad_last());
    local wrong_pin = match tls_client_finish(cap,c,sf.record,flip(pin(),0),20300101000000) { #tlsHandshakeFailure -> true, _ -> false };
    local bad_finished = match tls_client_finish(cap,c,invalid,pin(),20300101000000) { #tlsHandshakeFailure -> true, _ -> false };
    local good = match tls_client_finish(cap,c,sf.record,pin(),20300101000000) { #tlsHandshakeFailure -> false,
        cf -> match tls_server_finish(cap,sf.pending,cf.record) { #tlsHandshakeFailure -> false, st -> exchange(cf.traffic,st) } };
    if sig == signature() && c.phase == 3 && s.phase == 3 && wrong_pin && bad_finished && good && tls_sha256(sf.record) == server_flight_hash() { 1 } else { 0 }
}
"#);
    parity("tls13_peer_exchange", &src)
}

#[test]
fn der_certificate_and_signature() -> Res<()> {
    let mut src = String::from(
        "import net.tls13.x509.{tls_parse_certificate};\nimport net.tls13.signature.{tls_verify_server_signature};\nimport net.tls13.{tls_append_bytes};\n",
    );
    for (name, hex) in PUBLIC_FIXTURE
        .iter()
        .filter(|(n, _)| matches!(*n, "der" | "signature"))
    {
        src.push_str(&format!("{name}() -> [int] = {};\n", octets(hex)?));
    }
    let prefix = octets(
        "0100006c0303000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f000002130301000041002b0003020304003300260024001d00208f40c5adb68f25624ae5b214ea767a6ec94d829d3d7b5e1ad1ba6f3e2138285f000a00040002001d000d000400020804020000560303202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f00130300002e002b0002030400330024001d0020358072d6365880d1aeea329adf9121383851ed21a28e3b75e965d0d2cd1662540800000200000b0002e6000002e20002dd",
    )?;
    src.push_str(&format!(
        "transcript() -> [int] = tls_append_bytes(tls_append_bytes({prefix},der()),{});\n",
        octets("0000")?
    ));
    src.push_str(r#"
empty() -> [int] = [];
der_ok() -> bool {
    local cert = der();
    local leaf_ok = match tls_parse_certificate(cert) { #tlsBadCertificate -> false,
        leaf -> leaf.cn == [115,101,114,118,101,114,46,101,120,97,109,112,108,101] && leaf.before == 20200101000000
            && leaf.after == 20510101000000 && leaf.dns == [[115,101,114,118,101,114,46,101,120,97,109,112,108,101],[97,108,116,46,101,120,97,109,112,108,101]] && tls_verify_server_signature(leaf.public_key,transcript(),signature())
            && !tls_verify_server_signature(leaf.public_key,transcript().push(0),signature())
            && leaf.algorithm == [42,134,72,134,247,13,1,1,1] };
    local indef = cert.set(1,128) else #outOfBounds -> empty();
    local trunc = for i in 0..<(cert.len() - 1) { cert[i] else #outOfBounds -> 0 };
    leaf_ok && (match tls_parse_certificate(indef) { #tlsBadCertificate -> true, _ -> false })
        && (match tls_parse_certificate(trunc) { #tlsBadCertificate -> true, _ -> false })
        && (match tls_parse_certificate(cert.push(0)) { #tlsBadCertificate -> true, _ -> false })
}
main() -> int = if der_ok() { 1 } else { 0 };
"#);
    parity("tls13_der_and_certificate_verify", &src)
}

// Public DER, detached RSA-PSS signature, and independent reference wire records.
const PUBLIC_FIXTURE: &[(&str, &str)] = &[
    (
        "der",
        concat!(
            "308202d9308201c1a003020102020107300d06092a864886f70d01010b050030193117301506035504030c0e73657276",
            "65722e6578616d706c653020170d3230303130313030303030305a180f32303531303130313030303030305a30193117",
            "301506035504030c0e7365727665722e6578616d706c6530820122300d06092a864886f70d01010105000382010f0030",
            "82010a0282010100c0eacb01bd8b335a1ef449008e50e186df97d8b03a92629d7f827310bce0eb1decd03b314747a9f9",
            "5f4399e058b4416fbe493a3201c3ebf19048aeb1aba3d0a95419b541ab99c74d82c7690483f1ebf3b9c47b5de2cf9cbb",
            "1ceaa77f5df746b96a9e60c6cc378f9e831df635dd58767fc7ecee21344d47d9abd0e6866fb5383433685dc36f0784e5",
            "c51f72571097e455ee7507f1fe5232593594436ee6295a4e40bc6cac92240ee43d72a96dfc77cecdddf80b621a25f165",
            "a39a383e520b27b1253ca24f1311c6f577c75b78dc4c9a9ae162d59374eea80234e69487da7b066bfdd9eff88325e2da",
            "d6e616c5698336ce5a5ac5fc588d45d9ef5f59e2426341fb0203010001a32a302830260603551d11041f301d820e7365",
            "727665722e6578616d706c65820b616c742e6578616d706c65300d06092a864886f70d01010b050003820101007019c4",
            "ab14d0d83ed35ad2b7f5f126511660960037da58cf59fe09d8db7b5ce8fc5740e028be6de9a97eeab6758806d29fc9ea",
            "ffe6bfbfb856fb816aa432af7d34e66d570d6cbe21402e9b92095e68a28882cc05b5346d0aff13f3ec448a26e3897476",
            "639da6179992b3af7b9519b9e48153c4fc40ceab1ff4572a11f5b3955a74d7788c920ab6c27f57e1f585a44b538cf58e",
            "2ff6dc4112f4f0ba4f3e645103372967db6aeccc9d46f5bc36b3aec4b6fbcee43dd668ef264008fcd4c8744775a75208",
            "f133c60bf3bfd8eb6ef003e183b3f6b9ea71265f5ba1405697cc29e730ff4aad29aa0ab7b4b0c18fa68b48a62bef221a",
            "d20f963c6cebcd42f8c59d5a1a",
        ),
    ),
    (
        "signature",
        concat!(
            "62a0cddf877bc55e360bd6a6258fcf47557b1c6ba360f50d5752e1fd9f20d82fe69b5f83a3a7c958152c9b5c9d2fcf5b",
            "62e43340d8c133af36f8e1e47bb6902b05eb1450257c62158c9cd40b872511dc5856418f8075ad052070b1a366206d07",
            "2120701b7e7ea43b5a5b32ff46b3a1db75e85e3e86656c2ad15c6faebe5fba2659377129c7a92723df270d299b58a932",
            "d861c120738e985ee68ff9f0b5639a041c7c1737049315c351d712eb4a2d9b262bef788d8d22a382db2d6451ced538c9",
            "586ad273669e3e620792c106da600c54e1c93b0dd336225cff9db52b4d4962c9c7fd53deac07d19d223ff83e21887bdb",
            "03e28c2c34d40950bece071cb23fda43",
        ),
    ),
    (
        "pin",
        "da38487c4e2d8f06155aa76c84cfe55d9ad93e9c35b11713e028f98792c7277b",
    ),
    (
        "client_record",
        "17030300154cf35de2c8be9e5dff6cfbb5be6383190f8d4d4f70",
    ),
    (
        "server_record",
        "17030300158add271b9e917dace4c8a82405c3758e8dbac0e5ed",
    ),
    ("bad_last", "497170ace852451ac445eeb68625a1ca637c"),
    (
        "server_flight_hash",
        "c231aba61c102a700e1bed7ce6edec2b0359afe33e2553b86b4bbcf9bdd90576",
    ),
];

// Public test-only private operation parameters. No private keys are used by the TLS library.
const TEST_MODULUS: &str = "24353535294676198543833844565813354332773028905457977842870427810707838532159569181775443146260330674378081479877684308956812048579360007460027150799899109228323108072584639256740424737750916237363553191927105351195997883725585668435401527851836520650501041983242858321234125181636794960071065578295750818145270409835914916939435301256108166483372202728215190588208553916470517727439491879157100174220614320455010747408228240341319650732460090064739680780692908027701714355628719533915823969992337074098105501503184027986744797593019892746412402316355379256751056064088721588728569858667870529210113255309717562147323";
const TEST_EXPONENT: &str = "10507169800641116497950377222342424896414602115084258548546359790067740183653171466489029749333719577999869430768595795930670294331533239100599626202641977249270641657481529018782731581736668325824696709924697001048910358443059608585153362234685804044329801678398209262890512330032976729076543246701885992011500228635902637752262679065689255397155570964284828290649228436703247152742044706816722368206131916980157606570470978405750906638261156722343595594310013400679939914152161624353391036364719464095759528936598365580247966794493539195226877277886920448559211860897905102516238818357572135800011191684549302673033";

#[test]
fn published_primitive_vectors() -> Res<()> {
    let template = r#"
import crypto.aead.{aead_chacha20_poly1305_seal,aead_chacha20_poly1305_open,aead_empty_sealed};
import crypto.x25519.{x25519,x25519_public_key};
empty() -> [int] = [];
main() -> int {
    local k = for i in 0..<32 { 128 + i }; local nonce = NONCE; local aad = ADATA; local pt = TEXT;
    local sealed = aead_chacha20_poly1305_seal(k,nonce,aad,pt) else (#invalidKey | #counterOverflow) -> aead_empty_sealed();
    local opened = aead_chacha20_poly1305_open(k,nonce,aad,sealed.ciphertext,sealed.tag) else (#authFailed | #counterOverflow) -> empty();
    local ap = x25519_public_key(APRIV) else #invalidKey -> empty();
    local bp = x25519_public_key(BPRIV) else #invalidKey -> empty();
    local ab = x25519(APRIV,bp) else #invalidKey -> empty(); local ba = x25519(BPRIV,ap) else #invalidKey -> empty();
    if opened == pt && sealed.ciphertext == CIPHER && sealed.tag == TAG && ap == APUB && bp == BPUB && ab == SHARED && ba == SHARED { 1 } else { 0 }
}
"#;
    let mut src=template.replace("TEXT",&format!("{:?}",b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."));
    for (name, hex) in [
        (
            "APRIV",
            "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a",
        ),
        (
            "BPRIV",
            "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb",
        ),
        (
            "APUB",
            "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a",
        ),
        (
            "BPUB",
            "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f",
        ),
        (
            "SHARED",
            "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742",
        ),
        ("NONCE", "070000004041424344454647"),
        ("ADATA", "50515253c0c1c2c3c4c5c6c7"),
        ("TAG", "1ae10b594f09e26a7e902ecbd0600691"),
        (
            "CIPHER",
            concat!(
                "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6",
                "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b369",
                "2ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff",
                "4def08e4b7a9de576d26586cec64b6116"
            ),
        ),
    ] {
        src = src.replace(name, &octets(hex)?);
    }
    parity("tls13_rfc8439_rfc7748", &src)
}

#[test]
fn published_rfc8448_schedule() -> Res<()> {
    let mut src =
        String::from("import net.tls13.{tls_expand_label,tls_hkdf_extract};\nmain() -> int {\n");
    let zeros = "00".repeat(32);
    let extracts = [
        (
            zeros.as_str(),
            zeros.as_str(),
            "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a",
        ),
        (
            "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba",
            "8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d",
            "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac",
        ),
        (
            "43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4",
            zeros.as_str(),
            "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919",
        ),
    ];
    for (i, (salt, ikm, secret)) in extracts.iter().enumerate() {
        src.push_str(&format!(
            "local extract{i} = tls_hkdf_extract({},{}) == {};\n",
            octets(salt)?,
            octets(ikm)?,
            octets(secret)?
        ));
    }
    for (index, (secret, label, context, output)) in SCHEDULE.iter().enumerate() {
        src.push_str(&format!(
            "local v{index} = tls_expand_label({},{:?},{},{}) == {};\n",
            octets(secret)?,
            label.as_bytes(),
            octets(context)?,
            output.len() / 2,
            octets(output)?
        ));
    }
    let checks = (0..SCHEDULE.len())
        .map(|i| format!("v{i}"))
        .collect::<Vec<_>>()
        .join(" && ");
    src.push_str(&format!(
        "if extract0 && extract1 && extract2 && {checks} {{ 1 }} else {{ 0 }}\n}}\n"
    ));
    parity("tls13_rfc8448_labels", &src)
}

#[test]
fn published_rfc8448_finished_transcripts() -> Res<()> {
    // Complete handshake messages through CertificateVerify from section 3.
    let transcript = octets(concat!(
        "010000c00303cb34ecb1e78163ba1c38c6dacb196a6dffa21a8d9912ec18a2ef6283024dece700000613011303130201",
        "0000910000000b0009000006736572766572ff01000100000a00140012001d0017001800190100010101020103010400",
        "230000003300260024001d002099381de560e4bd43d23d8e435a7dbafeb3c06e51c13cae4d5413691e529aaf2c002b00",
        "03020304000d0020001e040305030603020308040805080604010501060102010402050206020202002d00020101001c",
        "00024001020000560303a6af06a4121860dc5e6e60249cd34c95930c8ac5cb1434dac155772ed3e2692800130100002e",
        "00330024001d0020c9828876112095fe66762bdbf7c672e156d6cc253b833df1dd69b1b04e751f0f002b000203040800",
        "00240022000a00140012001d00170018001901000101010201030104001c00024001000000000b0001b9000001b50001",
        "b0308201ac30820115a003020102020102300d06092a864886f70d01010b0500300e310c300a06035504031303727361",
        "301e170d3136303733303031323335395a170d3236303733303031323335395a300e310c300a06035504031303727361",
        "30819f300d06092a864886f70d010101050003818d0030818902818100b4bb498f8279303d980836399b36c6988c0c68",
        "de55e1bdb826d3901a2461eafd2de49a91d015abbc9a95137ace6c1af19eaa6af98c7ced43120998e187a80ee0ccb052",
        "4b1b018c3e0b63264d449a6d38e22a5fda430846748030530ef0461c8ca9d9efbfae8ea6d1d03e2bd193eff0ab9a8002",
        "c47428a6d35a8d88d79f7f1e3f0203010001a31a301830090603551d1304023000300b0603551d0f0404030205a0300d",
        "06092a864886f70d01010b05000381810085aad2a0e5b9276b908c65f73a7267170618a54c5f8a7b337d2df7a5943654",
        "17f2eae8f8a58c8f8172f9319cf36b7fd6c55b80f21a03015156726096fd335e5e67f2dbf102702e608ccae6bec1fc63",
        "a42a99be5c3eb7107c3c54e9b9eb2bd5203b1c3b84e0a8b2f759409ba3eac9d91d402dcc0cc8f8961229ac9187b42b4d",
        "e100000f000084080400805a747c5d88fa9bd2e55ab085a61015b7211f824cd484145ab3ff52f1fda8477b0b7abc90db",
        "78e2d33a5c141a078653fa6bef780c5ea248eeaaa785c4f394cab6d30bbe8d4859ee511f602957b15411ac027671459e",
        "46445c9ea58c181e818e95b8c3fb0bf3278409d3be152a3da5043e063dda65cdf5aea20d53dfacd42f74f3",
    ))?;
    let server = octets("b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38")?;
    let client = octets("b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21")?;
    let sf = octets("9b9b141d906337fbd2cbdce71df4deda4ab42c309572cb7fffee5454b78f0718")?;
    let cf = octets("a8ec436d677634ae525ac1fcebe11a039ec17694fac6e98527b642f2edd5ce61")?;
    let src = format!(
        r#"
import net.tls13.{{tls_verify_finished,tls_append_bytes}};
check(k: [int], t: [int], mac: [int]) -> bool = tls_verify_finished(k,t,mac) else #tlsBadRecordMac -> false;
main() -> int {{
    local tr = {transcript}; local server_mac = {sf}; local client_mac = {cf};
    local next = tls_append_bytes(tls_append_bytes(tr,[20,0,0,32]),server_mac);
    local wrong = server_mac.set(0,bitXor(server_mac[0] else #outOfBounds -> 0,1)) else #outOfBounds -> server_mac;
    if check({server},tr,server_mac) && check({client},next,client_mac)
        && !check({server},tr,wrong) && !check({client},tr,client_mac) {{ 1 }} else {{ 0 }}
}}
"#
    );
    parity("tls13_rfc8448_finished", &src)
}

// RFC 8448 section 3 uses TLS_AES_128_GCM_SHA256 and 16-byte write keys.
const SCHEDULE: &[(&str, &str, &str, &str)] = &[
    (
        "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a",
        "derived",
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba",
    ),
    (
        "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac",
        "c hs traffic",
        "860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8",
        "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21",
    ),
    (
        "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac",
        "s hs traffic",
        "860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8",
        "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38",
    ),
    (
        "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac",
        "derived",
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4",
    ),
    (
        "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38",
        "key",
        "",
        "3fce516009c21727d0f2e4e86ee403bc",
    ),
    (
        "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38",
        "iv",
        "",
        "5d313eb2671276ee13000b30",
    ),
    (
        "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38",
        "finished",
        "",
        "008d3b66f816ea559f96b537e885c31fc068bf492c652f01f288a1d8cdc19fc8",
    ),
    (
        "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919",
        "c ap traffic",
        "9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13",
        "9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5",
    ),
    (
        "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919",
        "s ap traffic",
        "9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13",
        "a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643",
    ),
    (
        "a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643",
        "key",
        "",
        "9f02283b6c9c07efc26bb9f2ac92e356",
    ),
    (
        "a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643",
        "iv",
        "",
        "cf782b88dd83549aadf1e984",
    ),
    (
        "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21",
        "key",
        "",
        "dbfaa693d1762c5b666af5d950258d01",
    ),
    (
        "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21",
        "iv",
        "",
        "5bd3c71b836e0b76bb73265f",
    ),
    (
        "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21",
        "finished",
        "",
        "b80ad01015fb2f0bd65ff7d4da5d6bf83f84821d1f87fdc7d3c75b5a7b42d9c4",
    ),
    (
        "9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5",
        "key",
        "",
        "17422dda596ed5d9acd890e3c63f5051",
    ),
    (
        "9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5",
        "iv",
        "",
        "5b78923dee08579033e523d9",
    ),
];

#[test]
fn record_boundaries_padding_and_negotiation() -> Res<()> {
    let src = r#"
import net.tls13.{TlsSession,TlsNetCap,TlsSealed,tls_session_init,tls_record_nonce,tls_seal_padded,tls_open,tls_empty_bytes};
import net.tls13.hello.{tls_write_hello,tls_read_hello};
import crypto.aead.{aead_chacha20_poly1305_seal,aead_empty_sealed};
import net.tls13.{tls_append_bytes};
open_content(st: TlsSession,cap: TlsNetCap,k: [int],iv: [int],wire: [int]) -> int {
    match tls_open(st,cap,k,iv,[23],wire) {
        #tlsBadRecordMac -> -1, #tlsEmptyRecord -> -2, #tlsSeqOverflow -> -3, #tlsTruncated -> -4,
        #capabilityDenied -> -5, #tlsInvalidContentType -> -6, #tlsInvalidVersion -> -7, #tlsRecordOverflow -> -8,
        out -> out.plaintext.len()
    }
}
main() -> int {
    local s = tls_session_init(); local cap: TlsNetCap = { can_send: true, can_recv: true, peer_bound: true };
    local k = for _i in 0..<32 { 0 }; local iv = for _i in 0..<12 { 0 };
    local penultimate = 18446744073709551614;
    local n = tls_record_nonce(iv,penultimate) else #tlsSeqOverflow -> tls_empty_bytes();
    local last = s with { send_seq = penultimate, recv_seq = penultimate };
    local enc: TlsSealed = tls_seal_padded(last,cap,k,iv,23,[0,7,0],8)
        else (#capabilityDenied | #tlsSeqOverflow | #tlsRecordOverflow) -> ({ session: s, record: [] });
    local overflow = match tls_seal_padded(enc.session,cap,k,iv,23,[],0) { #tlsSeqOverflow -> true, _ -> false };
    local padded = open_content(last,cap,k,iv,enc.record);
    local exhausted = open_content(last with { recv_seq = penultimate + 1 },cap,k,iv,enc.record);
    local hdr = [23,3,3,0,21];
    local z = aead_chacha20_poly1305_seal(k,iv,hdr,[0,0,0,0,0]) else (#invalidKey | #counterOverflow) -> aead_empty_sealed();
    local no_type = tls_append_bytes(tls_append_bytes(hdr,z.ciphertext),z.tag);
    local bad_aad = aead_chacha20_poly1305_seal(k,iv,[23,3,2,0,21],[0,7,23,0,0]) else (#invalidKey | #counterOverflow) -> aead_empty_sealed();
    local wrong = tls_append_bytes(tls_append_bytes(hdr,bad_aad.ciphertext),bad_aad.tag);
    local hello = tls_write_hello(true,k,[],k) else #tlsIllegalParameter -> tls_empty_bytes();
    local broken = hello.set(hello.len() - 33,31) else #outOfBounds -> tls_empty_bytes();
    local rejected = match tls_read_hello(broken,true) { #tlsIllegalParameter -> true, _ -> false };
    if n == [0,0,0,0,255,255,255,255,255,255,255,254] && overflow && exhausted == -3 && padded == 3 && rejected
        && open_content(s,cap,k,iv,no_type) == -1 && open_content(s,cap,k,iv,wrong) == -1 { 1 } else { 0 }
}
"#;
    parity("tls13_record_bounds", src)
}
