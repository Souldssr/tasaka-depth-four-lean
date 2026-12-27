import FourLieCertificate

/-! Kernel-checked witness for weight 34. -/
namespace TasakaFour.Packed.N034
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 11 :=
  if i < 26 then
    if i < 13 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            ⟨0,1,0,10,rfl⟩
          else
            if i < 2 then
              ⟨0,1,1,9,rfl⟩
            else
              ⟨0,1,2,8,rfl⟩
        else
          if i < 4 then
            ⟨0,1,3,7,rfl⟩
          else
            if i < 5 then
              ⟨0,1,4,6,rfl⟩
            else
              ⟨0,1,5,5,rfl⟩
      else
        if i < 9 then
          if i < 7 then
            ⟨0,1,6,4,rfl⟩
          else
            if i < 8 then
              ⟨0,1,7,3,rfl⟩
            else
              ⟨0,1,8,2,rfl⟩
        else
          if i < 11 then
            if i < 10 then
              ⟨0,1,9,1,rfl⟩
            else
              ⟨0,2,0,9,rfl⟩
          else
            if i < 12 then
              ⟨0,2,1,8,rfl⟩
            else
              ⟨0,2,2,7,rfl⟩
    else
      if i < 19 then
        if i < 16 then
          if i < 14 then
            ⟨0,2,3,6,rfl⟩
          else
            if i < 15 then
              ⟨0,2,4,5,rfl⟩
            else
              ⟨0,2,5,4,rfl⟩
        else
          if i < 17 then
            ⟨0,2,6,3,rfl⟩
          else
            if i < 18 then
              ⟨0,2,7,2,rfl⟩
            else
              ⟨0,3,1,7,rfl⟩
      else
        if i < 22 then
          if i < 20 then
            ⟨0,3,2,6,rfl⟩
          else
            if i < 21 then
              ⟨0,3,3,5,rfl⟩
            else
              ⟨0,3,4,4,rfl⟩
        else
          if i < 24 then
            if i < 23 then
              ⟨0,3,5,3,rfl⟩
            else
              ⟨0,3,6,2,rfl⟩
          else
            if i < 25 then
              ⟨0,3,7,1,rfl⟩
            else
              ⟨0,4,0,7,rfl⟩
  else
    if i < 39 then
      if i < 32 then
        if i < 29 then
          if i < 27 then
            ⟨0,4,1,6,rfl⟩
          else
            if i < 28 then
              ⟨0,4,2,5,rfl⟩
            else
              ⟨0,4,3,4,rfl⟩
        else
          if i < 30 then
            ⟨0,4,4,3,rfl⟩
          else
            if i < 31 then
              ⟨0,4,5,2,rfl⟩
            else
              ⟨0,4,6,1,rfl⟩
      else
        if i < 35 then
          if i < 33 then
            ⟨0,5,1,5,rfl⟩
          else
            if i < 34 then
              ⟨0,5,2,4,rfl⟩
            else
              ⟨0,5,3,3,rfl⟩
        else
          if i < 37 then
            if i < 36 then
              ⟨0,5,4,2,rfl⟩
            else
              ⟨0,5,5,1,rfl⟩
          else
            if i < 38 then
              ⟨0,6,1,4,rfl⟩
            else
              ⟨0,6,2,3,rfl⟩
    else
      if i < 45 then
        if i < 42 then
          if i < 40 then
            ⟨0,6,3,2,rfl⟩
          else
            if i < 41 then
              ⟨0,7,1,3,rfl⟩
            else
              ⟨0,7,2,2,rfl⟩
        else
          if i < 43 then
            ⟨0,7,3,1,rfl⟩
          else
            if i < 44 then
              ⟨1,3,1,6,rfl⟩
            else
              ⟨1,3,2,5,rfl⟩
      else
        if i < 48 then
          if i < 46 then
            ⟨1,3,3,4,rfl⟩
          else
            if i < 47 then
              ⟨1,3,4,3,rfl⟩
            else
              ⟨1,3,5,2,rfl⟩
        else
          if i < 50 then
            if i < 49 then
              ⟨1,4,2,4,rfl⟩
            else
              ⟨1,4,3,3,rfl⟩
          else
            if i < 51 then
              ⟨1,4,4,2,rfl⟩
            else
              ⟨1,5,2,3,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 8 then
    if a < 6 then
      0x0
    else
      if a < 7 then
        if b < 3 then
          if b < 1 then
            if c < 4 then
              0x0
            else
              if c < 5 then
                0x9f8407e90e0ead21de906f9fcdbf12ac982427670d8041cfdc52bc07a09e4b127
              else
                0x5cf00c886d60a1e2f2f88cd287653e27a981bdd6640112ae7adee60c8e337d1f6
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0xf6ca002c88f03c2fae2bf28608676c4b28014cdd105399793dd976ecb9c50805
                else
                  0x438b2ea37626e064a18420c2c85a5856645e0d23be297000c702eb630ea414a2d
              else
                if c < 3 then
                  0xc570252422eb30c4d1f82191245a2f4d8e2443184b07498c585e185245a5a9f27
                else
                  if c < 4 then
                    0x125e3a5eb878a93a14beb893233ee063fa9b308565a3241b4096364ef286ee135
                  else
                    0x47235c115a97b87c933461cf4d4cb23386c825fbe74fe7c245b9d3a8462be22ce
            else
              if c < 2 then
                if c < 1 then
                  0x66565e18ec351d7577d216760e8d6d10688b665d5b83ca3567ac6f8ba181774f2
                else
                  0x82f80649b86a46a09f74014199a851c53969d66a8762a9ee148d1b8bf18752b6b
              else
                if c < 3 then
                  0xe708fae6d934a6b0b95bf0f2058db709921e300e9c7c875ebc426beb70536d021
                else
                  0xa5b502ba068b26b7ac702c9c00d5783fbb64bd578122a6647860583d9034f07b5
        else
          if b < 4 then
            if c < 1 then
              0xcf92a02f46e6c1b4f153eac9394f470f2f6eb67d7b4abf321c55e0968140e4432
            else
              if c < 2 then
                0x558ad11f020d7d13d4408ee9c30f985176076325c30978680bbf54c5d1f77cc55
              else
                0x5672aed8e22e2d5847447c3250a29d50debd68a34856cc9704c24ee4ab548b213
          else
            if b < 5 then
              if c < 1 then
                0xe998c5e487c3cccf41da42e6774d8763ad3bc04a0eb0d5178bc928e3f2da24b9c
              else
                0x9f8b194b8eb56e920cd87564c93aea60e939008a9d6ee4df6ae6367b93b53898
            else
              0x3387e20f3d49e18022be1a21669536e10771f38108c26e7791c60795532166525
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0xe9c8334109a28d27c338250d3cf574ec75e27ac0439c7b17c2ce071ebb4f4ebc3
              else
                0xbf17e5f18c2a08d0304929360319a3ce1c92a58a8ae1b32a5eb5a6da742624048
            else
              if c < 3 then
                0x5a0a2b6e3c079d722837499367ed73374b90e0e17822b142d55804c1faf802041
              else
                if c < 4 then
                  0xe7467b3534d0a9a267a071a6a4644b2a781905a8931f7a5611664832f94eef410
                else
                  0x95e3aab1e0ba393c514c1ba673dfd859b0a87b91e4316a827df2819668ea68fdb
          else
            if c < 2 then
              if c < 1 then
                0x4f2f0827764d03b7c5c4e12e55a48935e5e34a8470461680452e03976ae78d5db
              else
                0xd94bb6f68159c4b282e86dca0b95a1d905388540a3a021bcdea552c04ac7c0db2
            else
              if c < 3 then
                0xe81bdad46a6786b0175384cf3257cc5c550b376a3219564d5e76d39a0a3537bc5
              else
                0x1db717049148f42df9bb45abd3b629a0aa7e50060f8321cd54d12c4543518da1d
        else
          if b < 3 then
            if c < 1 then
              0x8b3789499864a3b0623b189cd267ba98439a6dfccea76ec48cd11a84157dba4f8
            else
              if c < 2 then
                0xa1147eb781291255730aeb912dd9b668a24cafb5a13b839cb452656bdc4dcdbc6
              else
                0xdba548f52a60e9bcb9b0afaaca6d94788a3e2d2b282b30d23cbcfa4e11cfb377d
          else
            if b < 4 then
              if c < 1 then
                0x7ba4c700ace008eef95a774cd442cb5e5878902a85ce5717a450770d21232b1d2
              else
                0xe8e44418fc35aa17d4f052e8e828c149850316aa9ee95dd28084f2c25a55f6071
            else
              0x1e22caf1e33b25744e205bf9e1dac696dfed729dcdcaace24ea6f2f0160e65b58
  else
    if a < 10 then
      if a < 9 then
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x8b3c3324b17534b359c1f58c1ed5553f25e72a8490f5a69b6b062e6a77ab4e378
              else
                0x92a044330c35d03c30eff418a0d7a9b1bc431ced01d18b8eaae7019ba04fc38d0
            else
              if c < 3 then
                0xf76efa10bec66f56e2582431106ed5a9cca843b7d40f4647a772ca0d47c8483ab
              else
                0xe42a6adaa8cede12d3247133c4ab0148212b1b1025f30cab659dbbe3b5c67dfde
          else
            if c < 1 then
              0xd62bcdeb3958b89e8d41015445bc1bb234a607830e0a3327431551df5513cfb31
            else
              if c < 2 then
                0xcda985ca4c80ba2ab63b1ceba79eed26c87bc195d22ceb5044f74a59a8d5a2ef8
              else
                0xa9907d0bc3f08304f14d4c00a7bf9e83971beb0cca6a5de1967ee604e331db04e
        else
          if b < 3 then
            if c < 1 then
              0x7bebc3c0f2ad034816b4e4cda2903a086c1b98f8324edb0ee691b32a820ee4814
            else
              0x84355e4e8e13e14ce6e5e0009991a849e0dbc78c7f66ab8d83a11c546af3c3722
          else
            0x9f0110f9f19144fce938347c5cf4c9f3842c8ee76e052aa0642099913077422f5
      else
        if b < 1 then
          if c < 1 then
            0x686d4ad806c7bab929027bdb176f03201e5cac520e69541e81b9c57a86123fbb9
          else
            if c < 2 then
              0xe77d6b0b29399759b11aeab96539d04560c34096872d5c8efa444329a53e326cb
            else
              0xb2fcf3b0c57ac2334860347c9ad7957c6105ec5cb9050cc8075929e390204f4ba
        else
          if b < 2 then
            if c < 1 then
              0xa6401b17974bdce8d6405bba640fadd28f3336a91bf20f05a252869aacd3d8fd7
            else
              0x757ce04b25461ecbdf526dd1014530b713554c877eaa258952a0bae8ad8352dbc
          else
            0xce488e57b6bb048e1308d7b0cf659b21967b1a843b7ccdf8bd861400415c7bd94
    else
      if a < 11 then
        if b < 1 then
          if c < 1 then
            0x4936d38cbb886134638dcbad33e19c2ddda4adb2f2367bf0e1d18824534952531
          else
            0xe5e29e88e0191201113735cccad3d70fa6f29ecabd6beab709e156875748f1d37
        else
          0xf6f79298855e5003d0e99591e1ceca171a5cad6933413a5695c4d335f24859d72
      else
        0xe47c8f221b512184d9ddec372a29f86c9af288e7dae4f4f4bc948d632c2a8d6d8

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 1152)) &&& 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 576)) &&& 0xffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 288)) &&& 0xffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 144)) &&& 0xfffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 72)) &&& 0xffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff
  let x := (x ||| (x <<< 36)) &&& 0xf8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 41 31 68719476735 52 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 34 :=
  certifiedLie 31 41 31 68719476735 52 pick data valid

#print axioms TasakaFour.Packed.N034.iso
end TasakaFour.Packed.N034
