//! Verified zero-preserving Remez/Chebyshev minimax polynomial coefficient
//! tables for `Exp`, `Sin`, `Cos`, `Tanh`, `Sigmoid`, and `Gelu`
//! (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use super::types::RemezFuncKind;

pub(crate) struct PolyTier {
    pub(crate) degree: u8,
    pub(crate) coeffs: &'static [f64],
    pub(crate) primary_abs_err: f64,
    pub(crate) primary_rel_err: f64,
}

pub(crate) const EXP_TIERS: &[PolyTier] = &[
    PolyTier {
        degree: 3,
        coeffs: &[1.0, 1.0, 0.502_507_374_265_644_7, 0.167_167_854_788_021_04],
        primary_abs_err: 3.3e-4,
        primary_rel_err: 4.2e-4,
    },
    PolyTier {
        degree: 5,
        coeffs: &[
            1.0,
            1.0,
            0.499_997_489_900_275_3,
            0.166_666_308_251_872_29,
            0.041_833_804_078_400_46,
            0.008_357_200_148_407_17,
        ],
        primary_abs_err: 3.3e-7,
        primary_rel_err: 4.2e-7,
    },
    PolyTier {
        degree: 7,
        coeffs: &[
            1.0,
            1.0,
            0.500_000_001_345_768,
            0.166_666_666_816_128_68,
            0.041_666_465_006_121_73,
            0.008_333_310_934_781_25,
            0.001_393_364_102_818_85,
            0.000_198_909_806_728_3,
        ],
        primary_abs_err: 2.0e-10,
        primary_rel_err: 2.5e-10,
    },
];

pub(crate) const SIN_TIERS: &[PolyTier] = &[
    PolyTier {
        degree: 3,
        coeffs: &[0.0, 1.0, 0.0, -0.164_115_250_781_639_94],
        primary_abs_err: 1.25e-3,
        primary_rel_err: 1.75e-3,
    },
    PolyTier {
        degree: 5,
        coeffs: &[
            0.0,
            1.0,
            0.0,
            -0.166_657_310_012_784_44,
            0.0,
            0.008_211_855_507_309_556,
        ],
        primary_abs_err: 4.6e-6,
        primary_rel_err: 6.5e-6,
    },
    PolyTier {
        degree: 7,
        coeffs: &[
            0.0,
            1.0,
            0.0,
            -0.166_666_646_623_142_87,
            0.0,
            0.008_332_748_270_625_28,
            0.0,
            -0.000_195_878_908_799_202_83,
        ],
        primary_abs_err: 1.1e-8,
        primary_rel_err: 1.5e-8,
    },
];

pub(crate) const COS_TIERS: &[PolyTier] = &[
    PolyTier {
        degree: 2,
        coeffs: &[1.0, 0.0, -0.487_280_346_965_487_8],
        primary_abs_err: 7.8e-3,
        primary_rel_err: 1.1e-2,
    },
    PolyTier {
        degree: 4,
        coeffs: &[
            1.0,
            0.0,
            -0.499_934_663_546_315_66,
            0.0,
            0.040_818_139_326_856_37,
        ],
        primary_abs_err: 4.1e-5,
        primary_rel_err: 5.8e-5,
    },
    PolyTier {
        degree: 6,
        coeffs: &[
            1.0,
            0.0,
            -0.499_999_819_945_327_33,
            0.0,
            0.041_661_410_573_932_2,
            0.0,
            -0.001_366_116_696_357_939,
        ],
        primary_abs_err: 1.2e-7,
        primary_rel_err: 1.7e-7,
    },
];

pub(crate) const TANH_TIERS: &[PolyTier] = &[
    PolyTier {
        degree: 3,
        coeffs: &[0.0, 1.0, 0.0, -0.277_885_656_838_904_8],
        primary_abs_err: 4.0e-2,
        primary_rel_err: 5.3e-2,
    },
    PolyTier {
        degree: 5,
        coeffs: &[
            0.0,
            1.0,
            0.0,
            -0.328_601_719_842_905_3,
            0.0,
            0.093_563_136_154_369_84,
        ],
        primary_abs_err: 3.4e-3,
        primary_rel_err: 4.5e-3,
    },
    PolyTier {
        degree: 7,
        coeffs: &[
            0.0,
            1.0,
            0.0,
            -0.332_931_883_662_343_8,
            0.0,
            0.125_944_541_761_202_54,
            0.0,
            -0.031_704_176_228_649_16,
        ],
        primary_abs_err: 2.9e-4,
        primary_rel_err: 3.8e-4,
    },
];

pub(crate) const SIGMOID_TIERS: &[PolyTier] = &[
    PolyTier {
        degree: 3,
        coeffs: &[
            0.5,
            0.249_763_785_810_675_1,
            0.0,
            -0.018_919_719_990_663_712,
        ],
        primary_abs_err: 2.2e-4,
        primary_rel_err: 8.2e-4,
    },
    PolyTier {
        degree: 5,
        coeffs: &[
            0.5,
            0.249_994_309_788_744_26,
            0.0,
            -0.020_730_333_082_462_932,
            0.0,
            0.001_799_768_718_858_007,
        ],
        primary_abs_err: 5.3e-6,
        primary_rel_err: 2.0e-5,
    },
    PolyTier {
        degree: 7,
        coeffs: &[
            0.5,
            0.249_999_862_756_771_83,
            0.0,
            -0.020_828_927_644_636_91,
            0.0,
            0.002_060_928_035_252_491,
            0.0,
            -0.000_173_409_134_504_175,
        ],
        primary_abs_err: 1.3e-7,
        primary_rel_err: 4.8e-7,
    },
];

pub(crate) const GELU_TIERS: &[PolyTier] = &[
    PolyTier {
        degree: 4,
        coeffs: &[
            0.0,
            0.5,
            0.397_832_210_931_091_4,
            0.0,
            -0.057_474_863_886_254_06,
        ],
        primary_abs_err: 1.0e-3,
        primary_rel_err: 6.3e-3,
    },
    PolyTier {
        degree: 6,
        coeffs: &[
            0.0,
            0.5,
            0.398_910_123_057_041_2,
            0.0,
            -0.065_908_350_233_336_62,
            0.0,
            0.008_372_181_072_007_06,
        ],
        primary_abs_err: 3.0e-5,
        primary_rel_err: 1.9e-4,
    },
];

pub(crate) fn poly_tiers(func: RemezFuncKind) -> &'static [PolyTier] {
    match func {
        RemezFuncKind::Exp => EXP_TIERS,
        RemezFuncKind::Sin => SIN_TIERS,
        RemezFuncKind::Cos => COS_TIERS,
        RemezFuncKind::Tanh => TANH_TIERS,
        RemezFuncKind::Sigmoid => SIGMOID_TIERS,
        RemezFuncKind::Gelu => GELU_TIERS,
    }
}
