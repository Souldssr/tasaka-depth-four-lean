import FourLieCertificate

/-! Kernel-checked witness for weight 38. -/
namespace TasakaFour.Packed.N038
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 13 :=
  if i < 38 then
    if i < 19 then
      if i < 9 then
        if i < 4 then
          if i < 2 then
            if i < 1 then
              ⟨0,1,0,12,rfl⟩
            else
              ⟨0,1,1,11,rfl⟩
          else
            if i < 3 then
              ⟨0,1,2,10,rfl⟩
            else
              ⟨0,1,3,9,rfl⟩
        else
          if i < 6 then
            if i < 5 then
              ⟨0,1,4,8,rfl⟩
            else
              ⟨0,1,5,7,rfl⟩
          else
            if i < 7 then
              ⟨0,1,6,6,rfl⟩
            else
              if i < 8 then
                ⟨0,1,7,5,rfl⟩
              else
                ⟨0,1,8,4,rfl⟩
      else
        if i < 14 then
          if i < 11 then
            if i < 10 then
              ⟨0,1,9,3,rfl⟩
            else
              ⟨0,1,10,2,rfl⟩
          else
            if i < 12 then
              ⟨0,2,0,11,rfl⟩
            else
              if i < 13 then
                ⟨0,2,1,10,rfl⟩
              else
                ⟨0,2,2,9,rfl⟩
        else
          if i < 16 then
            if i < 15 then
              ⟨0,2,3,8,rfl⟩
            else
              ⟨0,2,4,7,rfl⟩
          else
            if i < 17 then
              ⟨0,2,5,6,rfl⟩
            else
              if i < 18 then
                ⟨0,2,6,5,rfl⟩
              else
                ⟨0,2,7,4,rfl⟩
    else
      if i < 28 then
        if i < 23 then
          if i < 21 then
            if i < 20 then
              ⟨0,2,8,3,rfl⟩
            else
              ⟨0,2,9,2,rfl⟩
          else
            if i < 22 then
              ⟨0,3,1,9,rfl⟩
            else
              ⟨0,3,2,8,rfl⟩
        else
          if i < 25 then
            if i < 24 then
              ⟨0,3,3,7,rfl⟩
            else
              ⟨0,3,4,6,rfl⟩
          else
            if i < 26 then
              ⟨0,3,5,5,rfl⟩
            else
              if i < 27 then
                ⟨0,3,6,4,rfl⟩
              else
                ⟨0,3,7,3,rfl⟩
      else
        if i < 33 then
          if i < 30 then
            if i < 29 then
              ⟨0,3,8,2,rfl⟩
            else
              ⟨0,3,9,1,rfl⟩
          else
            if i < 31 then
              ⟨0,4,0,9,rfl⟩
            else
              if i < 32 then
                ⟨0,4,1,8,rfl⟩
              else
                ⟨0,4,2,7,rfl⟩
        else
          if i < 35 then
            if i < 34 then
              ⟨0,4,3,6,rfl⟩
            else
              ⟨0,4,4,5,rfl⟩
          else
            if i < 36 then
              ⟨0,4,5,4,rfl⟩
            else
              if i < 37 then
                ⟨0,4,6,3,rfl⟩
              else
                ⟨0,4,7,2,rfl⟩
  else
    if i < 57 then
      if i < 47 then
        if i < 42 then
          if i < 40 then
            if i < 39 then
              ⟨0,5,1,7,rfl⟩
            else
              ⟨0,5,2,6,rfl⟩
          else
            if i < 41 then
              ⟨0,5,3,5,rfl⟩
            else
              ⟨0,5,4,4,rfl⟩
        else
          if i < 44 then
            if i < 43 then
              ⟨0,5,5,3,rfl⟩
            else
              ⟨0,5,6,2,rfl⟩
          else
            if i < 45 then
              ⟨0,5,7,1,rfl⟩
            else
              if i < 46 then
                ⟨0,6,1,6,rfl⟩
              else
                ⟨0,6,2,5,rfl⟩
      else
        if i < 52 then
          if i < 49 then
            if i < 48 then
              ⟨0,6,3,4,rfl⟩
            else
              ⟨0,6,4,3,rfl⟩
          else
            if i < 50 then
              ⟨0,6,5,2,rfl⟩
            else
              if i < 51 then
                ⟨0,6,6,1,rfl⟩
              else
                ⟨0,7,1,5,rfl⟩
        else
          if i < 54 then
            if i < 53 then
              ⟨0,7,2,4,rfl⟩
            else
              ⟨0,7,3,3,rfl⟩
          else
            if i < 55 then
              ⟨0,7,4,2,rfl⟩
            else
              if i < 56 then
                ⟨0,8,2,3,rfl⟩
              else
                ⟨0,8,3,2,rfl⟩
    else
      if i < 66 then
        if i < 61 then
          if i < 59 then
            if i < 58 then
              ⟨0,9,1,3,rfl⟩
            else
              ⟨0,9,2,2,rfl⟩
          else
            if i < 60 then
              ⟨1,3,1,8,rfl⟩
            else
              ⟨1,3,2,7,rfl⟩
        else
          if i < 63 then
            if i < 62 then
              ⟨1,3,3,6,rfl⟩
            else
              ⟨1,3,4,5,rfl⟩
          else
            if i < 64 then
              ⟨1,3,5,4,rfl⟩
            else
              if i < 65 then
                ⟨1,3,6,3,rfl⟩
              else
                ⟨1,4,2,6,rfl⟩
      else
        if i < 71 then
          if i < 68 then
            if i < 67 then
              ⟨1,4,3,5,rfl⟩
            else
              ⟨1,4,4,4,rfl⟩
          else
            if i < 69 then
              ⟨1,4,5,3,rfl⟩
            else
              if i < 70 then
                ⟨1,4,6,2,rfl⟩
              else
                ⟨1,5,2,5,rfl⟩
        else
          if i < 73 then
            if i < 72 then
              ⟨1,5,3,4,rfl⟩
            else
              ⟨1,5,4,3,rfl⟩
          else
            if i < 74 then
              ⟨1,5,5,2,rfl⟩
            else
              if i < 75 then
                ⟨1,6,2,4,rfl⟩
              else
                ⟨1,6,3,3,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 10 then
    if a < 8 then
      if a < 7 then
        0x0
      else
        if b < 3 then
          if b < 1 then
            if c < 6 then
              0x0
            else
              0x4433679c00000000000000000000000000000000000000000000000000000000
          else
            if b < 2 then
              if c < 3 then
                if c < 2 then
                  0x0
                else
                  0x9a62c2440e3c4c4a04d73b4a1e7a573f26cd25627c93124e0167adb1f3121c0a4c1d94de34968b70b892f9705c99adb
              else
                if c < 4 then
                  0x4c75df706631e0b5aaa17ce7d31c7e48c7975e2db8102d4cf921ed2aaf5c935ae681cfe5733441f4a62b43c2bcb38c2
                else
                  if c < 5 then
                    0x6c86881474be74624d4bf521d2eb418392aacee4a38cbebe171a001f312ab2737a73956f1615d1f5b8fd488654e487c
                  else
                    0xa95b2b69a83af0a39c31e695be56ed66bb6ac70439acd8043ca1ac8d740da22d04b90b4f8c6b29c607b646ea3d0d247
            else
              if c < 2 then
                if c < 1 then
                  0x2ae4771f376465c77597768de7325a95d6bbbc3ad3136d4c9639a1ef642b559200058335c45690e0db21dadb63ca2f0
                else
                  0xb756a5bc577a478319d7cf057d73319877a19de7d4f9714a8902a927da52dc66d8dc23caee1db75d46f4f19fc3ce1e0
              else
                if c < 3 then
                  0x902a36261c200029b125be5715ed9e532d50d783ca25beb8822d6dd071f12f5f7504531da78cdb6ea66177b5ade3237
                else
                  if c < 4 then
                    0x64c1abe2b484e9bba3291f7380b6aba1acde8fb3bbcefdae563acf01512dc83c37defbf69eb4cb71e0ec0c49a281b86
                  else
                    0xdda267710510d264156bd80ed4ccaf3826908fb30e46d01e4b48aeda4c2aa28e4b67af6bef7ad1816ded950393f671e
        else
          if b < 5 then
            if b < 4 then
              if c < 2 then
                if c < 1 then
                  0x46ad30df7c5641446ddc166c520741a04a122c374f9d401877d803997a344dde93165e4c9d415adb8d44d9f51d9323b
                else
                  0xb0a48149ea5012c3c15439afd7738002d2181ae00c9ece552429b13336e44b435ad64e6cd735eb56f6415a7518460ba
              else
                if c < 3 then
                  0x5867e29815c87cb887401ac6e486110a42e1e661bc7aa71da26bee0713104e86724926286893b0bbd91d693af6f4240
                else
                  0x413280fa34eb31ece96b58d87dbab452128898d2e37446389b7c67e41cf6f3ab0dde8876718ac4e0c319948aec09ef5
            else
              if c < 1 then
                0x5d8dae6920f1046f53c3a2d109439979d6f5c8931257cb0a3d8a332960fd5c96d63648ae17a9a522200cc2a1eb359e6
              else
                if c < 2 then
                  0x616d9c1c9a7de064ae555bdac4c24b9fb6261d935798fa85ee6c2908a2b28d33d489adde52788f4b9346b3260313a1c
                else
                  0xa3f51f2dd02117cf1a95db08130080c2b9edbe3cadd2b82928aada41c6c07ac182665cdeba0e59e8114d333a638bf40
          else
            if b < 6 then
              if c < 1 then
                0x3496605d6310448f2942cd8241f0f1903777817d440054d3324725c0db62a39e35ae067b4b349bb1ce82570067f1b28
              else
                0xaf3a9a3b421ceb9e30d6e9027004b915570403b17b7a9a0f015b4bb080480315ca6ac6770ebc30014867a53602832
            else
              0x4241413696df8ad59654be7d345715b7670da08e10c40ecdd781dcb43b3f3b8eaeed0c90b55561c417ccbda3a97957
    else
      if a < 9 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0xaa7c07cb535f2466eef259d0a6988d9b7808e8f39b62bc95e83babbdf844eb6e26a1d92e9f368baa2781692b6ef317d
              else
                if c < 2 then
                  0x41ca50db0a1768cbefcd3698398ba16d781f50f861c9ae4e885ca32983ac420a5dad976e36c877bb530f435c5173c90
                else
                  0xd472b54aa5a39d00abda7061329f8503cb03aeee44d5a5041b916fe8f71482b66d2f5945213b4b70356178a98a44265
            else
              if c < 4 then
                0x808e10294a9810db0988832f38577839c75ba53b18f97a9c5c4b8952937c5e4d51b7b4d2728eb1a5930d8c287b89df4
              else
                if c < 5 then
                  0x65f7e40f1e1772207c4f0a7e134784677260c0c326ebf2014d7357141d9196dd88173701e9bbeb2159571d1c161fca
                else
                  0xd1c4aaab05b4ab57e672f3167f0228bd39e555e9b905dba87e365e5b3975a46a31ad937cf95ecef6bd4dbe774cebb1d
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0x42e760aa9b85376a89e85d9f8ec5527c02c38da416d92b6cbe4978a455d50ebb9e932359dde01650c00d2382c6dcd16
                else
                  0x9c7e96820ed4e4a3ed27612e08a0490b26e3ae04c343da0b97bad8d5f6775911aadf8f3bd56bde8c2a2f182595aa7d
              else
                if c < 3 then
                  0xf0e1c158e6605a81c215458e778c7bbfa048be7878d5130784e40987f5a6f2c99ded9d0703034ed07daa1d966c009f9
                else
                  if c < 4 then
                    0x76b08a18262acfe9e9e2d1d2679a9cb96008bc9082adb76893c723e6bfdd1c660a43a739e38de2a1456497bf9eae302
                  else
                    0xd15c6044712d090a8f58c1f21bf8369352059c4e27ae9cd254015d61c30c9e256a8827a2d3d178760b300c23395df7c
            else
              if c < 2 then
                if c < 1 then
                  0x350d2e64c5295a61edf6193958b0f3cac76dece07a9ea09de64956c39cd9ca79b61034f78cba79f32588e3d8ab81ea5
                else
                  0xd8707e954385aa6e9ce2037de10381f6d83031371af611bb6aae34935b9af616c8bb8f2b469aeb035b05d0da9470007
              else
                if c < 3 then
                  0x61e9de4ad9b420cf7003e615ef0caa92b464b8a2e91a5caf297a2a4ca5674260bbec338f835d08c46b5aecd43324d6a
                else
                  0xced464f0d8d6cfb611d9790a4007be6658116b829668a515367aaca347c5f4ddb1c688b5ab5c52023e8e5afafc79eb2
        else
          if b < 4 then
            if c < 1 then
              0xd78eac94ab2e5085b73dca4559e83950a405571856d531cf2755e4ee8e1edec7c919c0dc5bca263da6254b79b74f473
            else
              if c < 2 then
                0x94c2242ad03efd9516db6b96f26529e9718692e9aa1092233c3cb0bbcb73b4e8614852eb1b5dc67d596d539a9298ae2
              else
                0x58e5a33e3035ac35d355206bb62df2ac0e015b701191bd52f6ecefb459565394d44c2d74c51755f6808d954e1db86db
          else
            if b < 5 then
              if c < 1 then
                0xd330e2a910f1d3e2e25b1cf70678ddf60452f9d65def3f29aad94e4626b0b3e6bc84e457198354cbc4c59a592aeaa5c
              else
                0x2482be032d74f6cc0e04a2145bc1817461b87b9d4003c9e125690a89b2737f26d1eef4d8d878391a4257399bd51381c
            else
              0xc0779cd020c398734170951f4295163b98860df53a2ed05d4563d830d5d9d1adbbfa68ca272dbc9009da6a18356f82a
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x360c9a0a08a36700bc4b7c4912371ad7aa9dab75736fe5b7c119648e9479436ad91f56aad4a4f1d7b4d8a0904fd28d3
              else
                0x635a9c8941d94ad35978191c7ec4db07a691391ee45c5205eb085225c75892a1849438cc7cfbb2a6d2fbc9d3d10754c
            else
              if c < 3 then
                0x383554e2caf7421c7052112662006e54cbb850b03c888a6e69578076c9068159e5da87e8a0a3adb857859cb2c80e1bd
              else
                if c < 4 then
                  0x432e4bdabb14a1e30c0ee3dd8c4dedf5858b587412b626d9eb3191d7b7c9d3a59aa030c792d2e0e7b95dc2e0efe2076
                else
                  0xd6b396121a0186a9ac29d638f23a5a76df63d031f349496fafc73c1ce811185925ef9645a00ab45025c8293ea25b8f1
          else
            if c < 2 then
              if c < 1 then
                0xef5f37a2697583d5be573eb61009dd44ca0651b75e018496c6158a52df3b509e87d04b56971a239e9f3cfea66ec09e6
              else
                0x6afacc8687adcf8491650d3afc1c5158c657c09cb78634e02b9a52b85aa29111954a52a22741b5d60431e4edf7eba58
            else
              if c < 3 then
                0xebee9c0026535fd454b71055d21de21e9735bf5989447627b3ee9061597e46f516663c7f4ecc5f034852e7be9d9380c
              else
                0x3a365d4b46401cbac0abf3ec8323064c1594adc86f242061fa088f2399b12caea86c723ef1bdba17200af03eac8446b
        else
          if b < 3 then
            if c < 1 then
              0x1c8ac7279e554b1568667982c775cfb986825aea84985a42fa99d73d0c4d88d3b5689c5e47336b2bf1ee72fb7ede86d
            else
              if c < 2 then
                0xf58b9cb618f307d8950342378e894e3de180d41e15e73df0a36aedc5788fc5365d819bcb332e85f92f31bdb640d3431
              else
                0xcc2efa0e9cb966386c308f39732dba48c392b7ba79a3e53c2121c9583079c918b6a82e6296e111f07ae93bcd218f488
          else
            if b < 4 then
              if c < 1 then
                0xdc1e1a046a1671bd463e20749daa54d8288516bee1264b3467b0586892e98b0f7268530acfca5308ecf75dc681b9e32
              else
                0x5bd54ec0d6aa52a5b56b0e3bb2a02f1ccd5bc129dab307005c1f67e95d66a275bdda65c94da9aa823fa935c12fe879d
            else
              0xeb2133c93d88752d3b3193c35eb59e33a6e44747f5273a82b6a49fd829c2a87766163aa84d483545d10537e029bc482
  else
    if a < 12 then
      if a < 11 then
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x6c1e4545d39f06c4113e68eed062efe99aa80c6c59d6aa29bb1dc20bdb29d4a72e7b311bc710e64e1a92fd43a3a1251
              else
                0x1573938e7619a7e0a7780e96f1e892f2e16e4e760544808b38a2895893afd260733ef20b3bd15074e8cb7751eada6e9
            else
              if c < 3 then
                0x51d5c003cce297a4580a74a3354a88ce35b185fc64a69c249065207245eada2085567b054900ed7488e44c298084d45
              else
                0x783a52d61a262cf03381baa0edc878eb50a64eb3e47ab0a5477b898a75e1ecab5c2deb00da0a968736cc8534e965ba5
          else
            if c < 1 then
              0x615ef00b2b1a05a79ae8a1b47685ed876b37dd2b953ac9225201783e5c332415e9a2b49949248efdab547af143192e9
            else
              if c < 2 then
                0x82081a08d65b8712a449d4209618c398d29dd75b2ce15a0fad28f9b5c0b9bce3ae585c660e91615801e881db770c4ab
              else
                0x815362ce589908fe51305de4d355fcee0338c9316c6a14a0b7e9f2fe08383962384ebc84d94119189ac51c2632ba136
        else
          if b < 3 then
            if c < 1 then
              0x19bc8a5bdcb15e809953325629f2798809bd2d5c311c8cf53560e6d7b6793230edfb3611146ca4ba2e7ca49a1df5a0f
            else
              0x4d3081d3da3149440651ecc9973dcb6a4dd4e28100c0b74e253469d9077715ed324651851e0cf01d51afa69688c6804
          else
            0x1f61c7ae94a5c226f64f34de92e40ecf2c9ad9c12384f27a816dc144f5e4e8988c019b943180b5c47e40ad5aa6953ca
      else
        if b < 1 then
          if c < 1 then
            0x709102b09b4b7186821459428d143a1f98b5eacad290fdca2113765582f93357adf049253d23b9b486c486a7d37c568
          else
            if c < 2 then
              0xfb8f462ef5687843eaf68ec3058a0a0210634c795f7c09079525c060479df47dbc5ea8e1ee26f2a6454f7845915a5d
            else
              0xc2839f222ab6c4d8eb5b9e2790a9284351d3af1440a20c5d698118dbc07ad0712abe5dbeb5c945a56d57c6087a3ba60
        else
          if b < 2 then
            if c < 1 then
              0x15edb393212496094687e2409c43da6a9e3b62a0f2d26507754918a00161431cfce1f29e508b5fa8326ae503d88d1fe
            else
              0x1d82f707329e6677b6c0c708189db3934c4be68ba53c67ad1db7842213bd7b53624b96904524f3ab2aa382d5813e3a6
          else
            0xcbde050f6235ef853a4bc63b990e42cdc40cae0381dd064e42ca9e13bf4d6750bab58ab60e055bce276e0dd11ac4a42
    else
      if a < 13 then
        if b < 1 then
          if c < 1 then
            0x8784082c133b0cd1d49cbc9d1307a8e364c84159d3f089381ca0127e9141edef4c6000808bb012221a965377d6e995c
          else
            0x4a51243d947e4b87ac0ec95f405246f12f89efcc6ee790230a46e2a78525a4aba473036b331e7a4f0d4308dbaba9a33
        else
          0x8421bb0f4ca1b8c269b54eab8d9071c9968c45a3d518a0ac13322e67e925a57354393a43a4821dfb904470953781870
      else
        0xa3bde2ac04ef3418dee6966093e95239c930bd20c2b92a7b1bac23d3d4fa414cfd3a0e52fcdf6b5ce95d688b3ae4dcd

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 2304)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1152)) &&& 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 576)) &&& 0xffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 288)) &&& 0xffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 144)) &&& 0xfffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 72)) &&& 0xffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff
  let x := (x ||| (x <<< 36)) &&& 0xf8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 41 31 68719476735 76 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 38 :=
  certifiedLie 31 41 31 68719476735 76 pick data valid

#print axioms TasakaFour.Packed.N038.iso
end TasakaFour.Packed.N038
