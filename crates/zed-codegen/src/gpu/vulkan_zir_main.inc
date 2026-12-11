static bool vk_ok(VkResult r, const char* step) {
  if (r == VK_SUCCESS) return true;
  fprintf(stderr, "Vulkan: %s failed (%d)\n", step, int(r));
  return false;
}

static uint32_t find_mem_type(VkPhysicalDevice pd, uint32_t bits, VkMemoryPropertyFlags flags) {
  VkPhysicalDeviceMemoryProperties mp{};
  vkGetPhysicalDeviceMemoryProperties(pd, &mp);
  for (uint32_t i = 0; i < mp.memoryTypeCount; ++i)
    if ((bits & (1u << i)) && ((mp.memoryTypes[i].propertyFlags & flags) == flags))
      return i;
  return UINT32_MAX;
}

static bool pick_device(VkInstance inst, VkPhysicalDevice* out_pd, uint32_t* out_qf) {
  uint32_t pcnt = 0;
  if (!vk_ok(vkEnumeratePhysicalDevices(inst, &pcnt, nullptr), "vkEnumeratePhysicalDevices"))
    return false;
  if (pcnt == 0) {
    fputs("Vulkan: no physical GPU devices available\n", stderr);
    return false;
  }
  std::vector<VkPhysicalDevice> pds(pcnt);
  if (!vk_ok(vkEnumeratePhysicalDevices(inst, &pcnt, pds.data()), "vkEnumeratePhysicalDevices"))
    return false;
  bool found = false;
  bool found_discrete = false;
  for (VkPhysicalDevice pd : pds) {
    VkPhysicalDeviceFeatures feats{};
    vkGetPhysicalDeviceFeatures(pd, &feats);
    if (!feats.shaderInt64 || !feats.shaderFloat64) continue;
    uint32_t qcnt = 0;
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &qcnt, nullptr);
    std::vector<VkQueueFamilyProperties> qps(qcnt);
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &qcnt, qps.data());
    uint32_t qf = UINT32_MAX;
    for (uint32_t i = 0; i < qcnt; ++i)
      if (qps[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qf = i; break; }
    if (qf == UINT32_MAX) continue;
    VkPhysicalDeviceProperties props{};
    vkGetPhysicalDeviceProperties(pd, &props);
    bool discrete = props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU;
    if (!found || (discrete && !found_discrete)) {
      *out_pd = pd;
      *out_qf = qf;
      found = true;
      found_discrete = discrete;
    }
  }
  if (!found) fputs("Vulkan: no compute device with shaderInt64/shaderFloat64\n", stderr);
  return found;
}

static bool load_spv(int argc, char** argv, std::vector<uint32_t>& words) {
  if (argc < 2) {
    size_t n = sizeof(ZED_SPV_WORDS) / sizeof(uint32_t);
    words.assign(ZED_SPV_WORDS, ZED_SPV_WORDS + n);
    return true;
  }
  FILE* f = fopen(argv[1], "rb");
  if (!f) { fprintf(stderr, "Vulkan: failed to open %s\n", argv[1]); return false; }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  if (sz < 20 || (sz % 4) != 0) {
    fclose(f);
    fputs("Vulkan: invalid SPIR-V module length\n", stderr);
    return false;
  }
  words.resize(size_t(sz) / 4);
  bool rd = fread(words.data(), 1, size_t(sz), f) == size_t(sz);
  fclose(f);
  if (!rd || words[0] != 0x07230203u) {
    fputs("Vulkan: invalid SPIR-V magic number\n", stderr);
    return false;
  }
  return true;
}

int main(int argc, char** argv) {
  std::vector<uint32_t> spv;
  if (!load_spv(argc, argv, spv)) return 2;
  VkApplicationInfo ai{};
  ai.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO;
  ai.pApplicationName = "zed_vk_exec";
  ai.applicationVersion = 1;
  ai.pEngineName = "zed";
  ai.engineVersion = 1;
  ai.apiVersion = VK_API_VERSION_1_2;
  VkInstanceCreateInfo ici{};
  ici.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO;
  ici.pApplicationInfo = &ai;
  VkInstance inst = VK_NULL_HANDLE;
  if (!vk_ok(vkCreateInstance(&ici, nullptr, &inst), "vkCreateInstance")) return 2;
  VkPhysicalDevice pd = VK_NULL_HANDLE;
  uint32_t qf = UINT32_MAX;
  if (!pick_device(inst, &pd, &qf)) { vkDestroyInstance(inst, nullptr); return 2; }
  float prio = 1.0f;
  VkDeviceQueueCreateInfo dqci{};
  dqci.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO;
  dqci.queueFamilyIndex = qf;
  dqci.queueCount = 1;
  dqci.pQueuePriorities = &prio;
  VkPhysicalDeviceFeatures enabled{};
  enabled.shaderInt64 = VK_TRUE;
  enabled.shaderFloat64 = VK_TRUE;
  VkDeviceCreateInfo dci{};
  dci.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO;
  dci.queueCreateInfoCount = 1;
  dci.pQueueCreateInfos = &dqci;
  dci.pEnabledFeatures = &enabled;
  VkDevice dev = VK_NULL_HANDLE;
  if (!vk_ok(vkCreateDevice(pd, &dci, nullptr, &dev), "vkCreateDevice")) {
    vkDestroyInstance(inst, nullptr); return 2;
  }
  VkQueue q = VK_NULL_HANDLE;
  vkGetDeviceQueue(dev, qf, 0, &q);
  VkShaderModuleCreateInfo smci{};
  smci.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO;
  smci.codeSize = spv.size() * sizeof(uint32_t);
  smci.pCode = spv.data();
  VkShaderModule sm = VK_NULL_HANDLE;
  if (!vk_ok(vkCreateShaderModule(dev, &smci, nullptr, &sm), "vkCreateShaderModule")) {
    vkDestroyDevice(dev, nullptr); vkDestroyInstance(inst, nullptr); return 2;
  }
  VkDeviceSize bytes = sizeof(VkState);
  VkBufferCreateInfo bci{};
  bci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
  bci.size = bytes;
  bci.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
  bci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
  VkBuffer buf = VK_NULL_HANDLE;
  VkDeviceMemory mem = VK_NULL_HANDLE;
  if (!vk_ok(vkCreateBuffer(dev, &bci, nullptr, &buf), "vkCreateBuffer")) return 2;
  VkMemoryRequirements mr{};
  vkGetBufferMemoryRequirements(dev, buf, &mr);
  uint32_t mt = find_mem_type(pd, mr.memoryTypeBits,
      VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
  if (mt == UINT32_MAX) { fputs("Vulkan: no host-coherent memory type\n", stderr); return 2; }
  VkMemoryAllocateInfo mai{};
  mai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
  mai.allocationSize = mr.size;
  mai.memoryTypeIndex = mt;
  if (!vk_ok(vkAllocateMemory(dev, &mai, nullptr, &mem), "vkAllocateMemory") ||
      !vk_ok(vkBindBufferMemory(dev, buf, mem, 0), "vkBindBufferMemory")) return 2;
  void* mapped = nullptr;
  if (!vk_ok(vkMapMemory(dev, mem, 0, bytes, 0, &mapped), "vkMapMemory")) return 2;
  auto* st = static_cast<VkState*>(mapped);
  st->answer = {0, 0}; st->failed = 0; st->first_nan = -1; st->used = 0;
  vkUnmapMemory(dev, mem);
  VkDescriptorSetLayoutBinding bnd{};
  bnd.binding = 0;
  bnd.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
  bnd.descriptorCount = 1;
  bnd.stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
  VkDescriptorSetLayoutCreateInfo dslci{};
  dslci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO;
  dslci.bindingCount = 1;
  dslci.pBindings = &bnd;
  VkDescriptorSetLayout dsl = VK_NULL_HANDLE;
  VkPipelineLayout pl = VK_NULL_HANDLE;
  VkPipeline pipe = VK_NULL_HANDLE;
  VkDescriptorPool dp = VK_NULL_HANDLE;
  VkDescriptorSet ds = VK_NULL_HANDLE;
  VkCommandPool cp = VK_NULL_HANDLE;
  VkCommandBuffer cb = VK_NULL_HANDLE;
  if (!vk_ok(vkCreateDescriptorSetLayout(dev, &dslci, nullptr, &dsl), "vkCreateDescriptorSetLayout")) return 2;
  VkPipelineLayoutCreateInfo plci{};
  plci.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO;
  plci.setLayoutCount = 1;
  plci.pSetLayouts = &dsl;
  if (!vk_ok(vkCreatePipelineLayout(dev, &plci, nullptr, &pl), "vkCreatePipelineLayout")) return 2;
  VkComputePipelineCreateInfo cpci{};
  cpci.sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO;
  cpci.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
  cpci.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
  cpci.stage.module = sm;
  cpci.stage.pName = "main";
  cpci.layout = pl;
  if (!vk_ok(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, nullptr, &pipe), "vkCreateComputePipelines")) return 2;
  VkDescriptorPoolSize dps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1};
  VkDescriptorPoolCreateInfo dpci{};
  dpci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO;
  dpci.maxSets = 1;
  dpci.poolSizeCount = 1;
  dpci.pPoolSizes = &dps;
  if (!vk_ok(vkCreateDescriptorPool(dev, &dpci, nullptr, &dp), "vkCreateDescriptorPool")) return 2;
  VkDescriptorSetAllocateInfo dsai{};
  dsai.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO;
  dsai.descriptorPool = dp;
  dsai.descriptorSetCount = 1;
  dsai.pSetLayouts = &dsl;
  if (!vk_ok(vkAllocateDescriptorSets(dev, &dsai, &ds), "vkAllocateDescriptorSets")) return 2;
  VkDescriptorBufferInfo dbi{buf, 0, bytes};
  VkWriteDescriptorSet wds{};
  wds.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
  wds.dstSet = ds;
  wds.dstBinding = 0;
  wds.descriptorCount = 1;
  wds.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
  wds.pBufferInfo = &dbi;
  vkUpdateDescriptorSets(dev, 1, &wds, 0, nullptr);
  VkCommandPoolCreateInfo cmdpci{};
  cmdpci.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO;
  cmdpci.queueFamilyIndex = qf;
  if (!vk_ok(vkCreateCommandPool(dev, &cmdpci, nullptr, &cp), "vkCreateCommandPool")) return 2;
  VkCommandBufferAllocateInfo cbai{};
  cbai.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO;
  cbai.commandPool = cp;
  cbai.level = VK_COMMAND_BUFFER_LEVEL_PRIMARY;
  cbai.commandBufferCount = 1;
  if (!vk_ok(vkAllocateCommandBuffers(dev, &cbai, &cb), "vkAllocateCommandBuffers")) return 2;
  VkCommandBufferBeginInfo cbbi{};
  cbbi.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO;
  cbbi.flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
  if (!vk_ok(vkBeginCommandBuffer(cb, &cbbi), "vkBeginCommandBuffer")) return 2;
  vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
  vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &ds, 0, nullptr);
  vkCmdDispatch(cb, 1, 1, 1);
  if (!vk_ok(vkEndCommandBuffer(cb), "vkEndCommandBuffer")) return 2;
  VkSubmitInfo si{};
  si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
  si.commandBufferCount = 1;
  si.pCommandBuffers = &cb;
  if (!vk_ok(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE), "vkQueueSubmit") ||
      !vk_ok(vkQueueWaitIdle(q), "vkQueueWaitIdle")) return 2;
  if (!vk_ok(vkMapMemory(dev, mem, 0, bytes, 0, &mapped), "vkMapMemory")) return 2;
  st = static_cast<VkState*>(mapped);
  int bad = st->failed;
  int count = st->used;
  int node = st->first_nan;
  W result = st->answer;
  std::vector<W> items;
  if (!bad && count > 0 && count <= HEAP_SIZE) {
    items.assign(st->heap, st->heap + count);
  }
  vkUnmapMemory(dev, mem);
  vkDestroyCommandPool(dev, cp, nullptr);
  vkDestroyDescriptorPool(dev, dp, nullptr);
  vkDestroyPipeline(dev, pipe, nullptr);
  vkDestroyPipelineLayout(dev, pl, nullptr);
  vkDestroyDescriptorSetLayout(dev, dsl, nullptr);
  vkDestroyShaderModule(dev, sm, nullptr);
  vkDestroyBuffer(dev, buf, nullptr);
  vkFreeMemory(dev, mem, nullptr);
  vkDestroyDevice(dev, nullptr);
  vkDestroyInstance(inst, nullptr);
  if (bad || count < 0 || count > HEAP_SIZE) {
    fputs("device numeric, arena or call-frame limit exceeded\n", stderr);
    return 2;
  }
  origin(node);
  if (!render(result, items.data(), 0)) return 2;
  puts("");
  return 0;
}
