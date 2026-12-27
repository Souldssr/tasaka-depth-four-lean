import FourLieCertificate

/-! Kernel-checked witness for weight 44. -/
namespace TasakaFour.Packed.N044
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 16 :=
  if i < 62 then
    if i < 31 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            if i < 1 then
              ⟨0,1,0,15,rfl⟩
            else
              if i < 2 then
                ⟨0,1,1,14,rfl⟩
              else
                ⟨0,1,2,13,rfl⟩
          else
            if i < 5 then
              if i < 4 then
                ⟨0,1,3,12,rfl⟩
              else
                ⟨0,1,4,11,rfl⟩
            else
              if i < 6 then
                ⟨0,1,5,10,rfl⟩
              else
                ⟨0,1,6,9,rfl⟩
        else
          if i < 11 then
            if i < 9 then
              if i < 8 then
                ⟨0,1,7,8,rfl⟩
              else
                ⟨0,1,8,7,rfl⟩
            else
              if i < 10 then
                ⟨0,1,9,6,rfl⟩
              else
                ⟨0,1,10,5,rfl⟩
          else
            if i < 13 then
              if i < 12 then
                ⟨0,1,11,4,rfl⟩
              else
                ⟨0,1,12,3,rfl⟩
            else
              if i < 14 then
                ⟨0,2,0,14,rfl⟩
              else
                ⟨0,2,1,13,rfl⟩
      else
        if i < 23 then
          if i < 19 then
            if i < 17 then
              if i < 16 then
                ⟨0,2,2,12,rfl⟩
              else
                ⟨0,2,3,11,rfl⟩
            else
              if i < 18 then
                ⟨0,2,4,10,rfl⟩
              else
                ⟨0,2,5,9,rfl⟩
          else
            if i < 21 then
              if i < 20 then
                ⟨0,2,6,8,rfl⟩
              else
                ⟨0,2,7,7,rfl⟩
            else
              if i < 22 then
                ⟨0,2,8,6,rfl⟩
              else
                ⟨0,2,9,5,rfl⟩
        else
          if i < 27 then
            if i < 25 then
              if i < 24 then
                ⟨0,2,10,4,rfl⟩
              else
                ⟨0,2,11,3,rfl⟩
            else
              if i < 26 then
                ⟨0,2,12,2,rfl⟩
              else
                ⟨0,3,1,12,rfl⟩
          else
            if i < 29 then
              if i < 28 then
                ⟨0,3,2,11,rfl⟩
              else
                ⟨0,3,3,10,rfl⟩
            else
              if i < 30 then
                ⟨0,3,4,9,rfl⟩
              else
                ⟨0,3,5,8,rfl⟩
    else
      if i < 46 then
        if i < 38 then
          if i < 34 then
            if i < 32 then
              ⟨0,3,6,7,rfl⟩
            else
              if i < 33 then
                ⟨0,3,7,6,rfl⟩
              else
                ⟨0,3,8,5,rfl⟩
          else
            if i < 36 then
              if i < 35 then
                ⟨0,3,9,4,rfl⟩
              else
                ⟨0,3,10,3,rfl⟩
            else
              if i < 37 then
                ⟨0,3,11,2,rfl⟩
              else
                ⟨0,4,0,12,rfl⟩
        else
          if i < 42 then
            if i < 40 then
              if i < 39 then
                ⟨0,4,1,11,rfl⟩
              else
                ⟨0,4,2,10,rfl⟩
            else
              if i < 41 then
                ⟨0,4,3,9,rfl⟩
              else
                ⟨0,4,4,8,rfl⟩
          else
            if i < 44 then
              if i < 43 then
                ⟨0,4,5,7,rfl⟩
              else
                ⟨0,4,6,6,rfl⟩
            else
              if i < 45 then
                ⟨0,4,7,5,rfl⟩
              else
                ⟨0,4,8,4,rfl⟩
      else
        if i < 54 then
          if i < 50 then
            if i < 48 then
              if i < 47 then
                ⟨0,4,9,3,rfl⟩
              else
                ⟨0,4,10,2,rfl⟩
            else
              if i < 49 then
                ⟨0,5,1,10,rfl⟩
              else
                ⟨0,5,2,9,rfl⟩
          else
            if i < 52 then
              if i < 51 then
                ⟨0,5,3,8,rfl⟩
              else
                ⟨0,5,4,7,rfl⟩
            else
              if i < 53 then
                ⟨0,5,5,6,rfl⟩
              else
                ⟨0,5,6,5,rfl⟩
        else
          if i < 58 then
            if i < 56 then
              if i < 55 then
                ⟨0,5,7,4,rfl⟩
              else
                ⟨0,5,8,3,rfl⟩
            else
              if i < 57 then
                ⟨0,5,9,2,rfl⟩
              else
                ⟨0,6,1,9,rfl⟩
          else
            if i < 60 then
              if i < 59 then
                ⟨0,6,2,8,rfl⟩
              else
                ⟨0,6,3,7,rfl⟩
            else
              if i < 61 then
                ⟨0,6,4,6,rfl⟩
              else
                ⟨0,6,5,5,rfl⟩
  else
    if i < 93 then
      if i < 77 then
        if i < 69 then
          if i < 65 then
            if i < 63 then
              ⟨0,6,6,4,rfl⟩
            else
              if i < 64 then
                ⟨0,6,7,3,rfl⟩
              else
                ⟨0,6,8,2,rfl⟩
          else
            if i < 67 then
              if i < 66 then
                ⟨0,6,9,1,rfl⟩
              else
                ⟨0,7,1,8,rfl⟩
            else
              if i < 68 then
                ⟨0,7,2,7,rfl⟩
              else
                ⟨0,7,3,6,rfl⟩
        else
          if i < 73 then
            if i < 71 then
              if i < 70 then
                ⟨0,7,4,5,rfl⟩
              else
                ⟨0,7,5,4,rfl⟩
            else
              if i < 72 then
                ⟨0,7,6,3,rfl⟩
              else
                ⟨0,7,7,2,rfl⟩
          else
            if i < 75 then
              if i < 74 then
                ⟨0,8,2,6,rfl⟩
              else
                ⟨0,8,3,5,rfl⟩
            else
              if i < 76 then
                ⟨0,8,4,4,rfl⟩
              else
                ⟨0,8,5,3,rfl⟩
      else
        if i < 85 then
          if i < 81 then
            if i < 79 then
              if i < 78 then
                ⟨0,8,6,2,rfl⟩
              else
                ⟨0,9,1,6,rfl⟩
            else
              if i < 80 then
                ⟨0,9,2,5,rfl⟩
              else
                ⟨0,9,3,4,rfl⟩
          else
            if i < 83 then
              if i < 82 then
                ⟨0,9,4,3,rfl⟩
              else
                ⟨0,9,5,2,rfl⟩
            else
              if i < 84 then
                ⟨0,10,2,4,rfl⟩
              else
                ⟨0,10,3,3,rfl⟩
        else
          if i < 89 then
            if i < 87 then
              if i < 86 then
                ⟨0,10,4,2,rfl⟩
              else
                ⟨0,11,2,3,rfl⟩
            else
              if i < 88 then
                ⟨0,11,3,2,rfl⟩
              else
                ⟨1,3,1,11,rfl⟩
          else
            if i < 91 then
              if i < 90 then
                ⟨1,3,2,10,rfl⟩
              else
                ⟨1,3,3,9,rfl⟩
            else
              if i < 92 then
                ⟨1,3,4,8,rfl⟩
              else
                ⟨1,3,5,7,rfl⟩
    else
      if i < 109 then
        if i < 101 then
          if i < 97 then
            if i < 95 then
              if i < 94 then
                ⟨1,3,6,6,rfl⟩
              else
                ⟨1,3,7,5,rfl⟩
            else
              if i < 96 then
                ⟨1,3,8,4,rfl⟩
              else
                ⟨1,3,9,3,rfl⟩
          else
            if i < 99 then
              if i < 98 then
                ⟨1,4,2,9,rfl⟩
              else
                ⟨1,4,3,8,rfl⟩
            else
              if i < 100 then
                ⟨1,4,4,7,rfl⟩
              else
                ⟨1,4,5,6,rfl⟩
        else
          if i < 105 then
            if i < 103 then
              if i < 102 then
                ⟨1,4,6,5,rfl⟩
              else
                ⟨1,4,7,4,rfl⟩
            else
              if i < 104 then
                ⟨1,4,8,3,rfl⟩
              else
                ⟨1,5,2,8,rfl⟩
          else
            if i < 107 then
              if i < 106 then
                ⟨1,5,3,7,rfl⟩
              else
                ⟨1,5,4,6,rfl⟩
            else
              if i < 108 then
                ⟨1,5,5,5,rfl⟩
              else
                ⟨1,5,6,4,rfl⟩
      else
        if i < 117 then
          if i < 113 then
            if i < 111 then
              if i < 110 then
                ⟨1,5,7,3,rfl⟩
              else
                ⟨1,5,8,2,rfl⟩
            else
              if i < 112 then
                ⟨1,6,2,7,rfl⟩
              else
                ⟨1,6,3,6,rfl⟩
          else
            if i < 115 then
              if i < 114 then
                ⟨1,6,4,5,rfl⟩
              else
                ⟨1,6,5,4,rfl⟩
            else
              if i < 116 then
                ⟨1,6,6,3,rfl⟩
              else
                ⟨1,7,3,5,rfl⟩
        else
          if i < 121 then
            if i < 119 then
              if i < 118 then
                ⟨1,7,4,4,rfl⟩
              else
                ⟨1,7,5,3,rfl⟩
            else
              if i < 120 then
                ⟨1,8,2,5,rfl⟩
              else
                ⟨1,8,3,4,rfl⟩
          else
            if i < 123 then
              if i < 122 then
                ⟨1,8,4,3,rfl⟩
              else
                ⟨2,5,3,6,rfl⟩
            else
              if i < 124 then
                ⟨2,5,4,5,rfl⟩
              else
                ⟨2,5,5,4,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 12 then
    if a < 9 then
      if a < 8 then
        0x0
      else
        if b < 7 then
          if b < 6 then
            0x0
          else
            if c < 1 then
              0x0
            else
              if c < 2 then
                0x31e17a34bc5063adc59a227d88d1c5220fa80e24dbdfef34156c594d0661b7ecce79985cf13d8c90e57a533497aa931b1e0e529c6c05da1c8ae898d4ab1125f015e3eca197eaf22c7623bf0c9dc3bbf311ed85898813b7367eeb05ad355f
              else
                0x1427808f4df84c0df0406f378a9e1ab8c236afa0f9e36ea21523bef50784cb87a3796f2625d04190c76467aa133495a08398494e0cee2f3289ca66077a6f6484c9a4f4794d20a0cdf566cb336ef99ad126b1774b681f32a1db57970a1b1a
        else
          if b < 8 then
            if c < 1 then
              0x267724b2a5c362600d6ce67925e5005306f8226f23b4ccf9b2216464384c1fefb22b6b8538ab1a10007214ed630145d55a89f9a1ac1dc9af9b69075b68df7947dc1e690c3e5879c1ef972d6ca7979ba29ec13da2edb5734cbe4d3c24d2a4
            else
              0x264477cb4632a83bb7a817246eebca37905114012d6278c1d8e75e59e60537d52991d1dbcda63461b6c674144a55e73e5b37a37b3b0242555e106da28a0cfd7adce1b5a25a2801c49b9e9671e2e1ea6edae0b031640513b33eac005d7ea4
          else
            0x1a3efd30b7471422176b87862dd29f0b36e871ed82246f9bf72d64ba44a2f74ac6392dc6cb9cfc91074278bcddaa75b2b16e58dc6df3eb7eaab64d0ed11939aa87404231a8d95ce58e9046c8cf060823bc0585340b8988f07f0d23d6c5d0
    else
      if a < 10 then
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x102b3b157ae8544f5ae9145e30d406524a0cb971e4d4101c60df73c0889e8653901c8de8deda60faf783b6495f5e7716969abc787b8899e9c39ceb029cc61eb2c31f575eb7b731dc587c8b41899bce21e612e44bc2507cf4789a595e02c
                  else
                    0x35ec9c6ad95d24ce0673526573ab008574a9fb3de9c05db6b7edbf04a591376594b915aa4f028e8d25f1b1be3bee96047616961ebeab5cf1767a62d9848a89a28fa76cc90db1dd3f13c27157ac83c093773870dbde82ade21b616dc9ba0a
                else
                  if c < 3 then
                    0x2d84bc8d65415413762ac9323609e0a198d232b526c62afe52bd8dc9187056c36cea6e0912c07adbde0c94b569753d33ea74952974ad125705129cf383e85a130fa3d0548ec03c08923d6cd568043a58e8d3b762ad04d215bc8dc5caaa32
                  else
                    0x1f1a5d2770b3840981124b1691eb6a2cdd2e5d96c5ddeaaacfc5776761922e5f2bf011c8126f35439d773c7debd3e1915e0f224486d7db6607db8585ad10dd99b36d72b95e60f0e087d7538f50c393e7a8dddfc0626f50438cd19b939025
              else
                if c < 6 then
                  if c < 5 then
                    0x273f51658f4d0783762f65c70d3e3cfab01e6561e4ad4646f739b0deb5286d9a419e300de5f0435524335b48ac69dd3c6d6c135f21a225849e36e0666f94f557910105053c5f5939eb248894b60bdc9b2aded1be46e34243b08d91ca8873
                  else
                    0x3230a4768fbd863c4dd8da8e0287c10462e5f55cd0f674e6b67a5c5eb6f3764fec6023ab9498c784f0005c976cce4d3a6da4c5589b28e18cd188488d485d457832502e6814f4293e4ce8c349462d584ccdad25b0b2099801e8d1db72162
                else
                  if c < 7 then
                    0x35ba5ee2cbcb6c427a0420b1b14b23e768d50eef44d5503436d9409c7babd3470ee635630b6843f899b9313629dedc132c4d46f285518a321f0e0983d2acd3172ea21a1843f05bcb1af27734d241326f7e7187121300e57791b9764a9711
                  else
                    0x2502b884dd0d675202b365c9d7c3cb74316e2b96a039e770e22f28ec13a4c8905670b87e578844131f84dbe7b2a6d279774983b050516b74d2ef1676b7e6be74a7901c79428c377a2a04740d5fc30c428c79ae7f5614ece2d362d8841d5
            else
              if c < 3 then
                if c < 1 then
                  0x2e75e4438085c5aac36f64046be7804f64a2138b97afe50b4ca1e5d50553fa7f95999c5bb8aee7354b870c4428b4a9db5194b2073218ad627ed27ef0bad699d8a2b2aaaf454bbd53da82e9dd040dafb688eef1d64b4875b74c8bef4d0e1b
                else
                  if c < 2 then
                    0x2b14cd9ef0f7df583d7bbe6653e2804fbc2460c92b22705d958b546d73a899e8da094203935efb28a4133868a9ecf156d22d0cdbdd2c832ad90e4b694a3d6d556d07082dd4ad109857c28acf2fbeb3e1e09ce9700b2118accdec1dc1fa61
                  else
                    0x1f5e2e6133ccd8a0c3f07dcea52d5c8063186bcfbccc0d34d97e12658ba5515d3145e58da8907b4c0cbcd6583e6c0703e6f241fc08b4cd999bd314158c1b4aa5b88927eaf0f7d667ce36195ebe44539b4633a7c92c45154b49a08a3ad0b3
              else
                if c < 5 then
                  if c < 4 then
                    0x3ac95a94309182b5f7fa16346e5c72e174c77a7a8d76ee94403db8cdbb609f8fa9faaaaaa515e275533578bd91ea548703d6d8c43d5e2c2cc6bbd506e0237901f31c30a5ed23e84aa6e520c99cdaf4bd7cd0c748d98ca93c3e83ed5571ed
                  else
                    0x16d480c8e01474a00ee68d1807aa29f0d97608663043222cec2d86a47d34cee5180e1949deb4a61b83b99fee4eb07a7107a78424e115609b7ea674d1954000ec0e73d500f5d9c27292c2f330694117b8f46f56022288545d20b15a26de11
                else
                  if c < 6 then
                    0x2b1c327a89de3a0f54e13787ac1d0926765e0fe81167c5a1c265f9c2d41b251649e77a0c2a0fbeba4ab5cfa65e06a24ea286bbf91848220084f61ccd08007d290e8ee70c1c5ed07957df8ec25d5f23bfc1e3bbb366d01da6f0560ca34c15
                  else
                    0x356570eddddd3172f3d43fc95d02eac1b6cec9b5f5e3315b38401c736c5da9b67a642f354c88c8e8c8467cab3b677c8798ca2d64e25d1f325e5f7e3014406eac885b3765cc94b1a325c61d8f2f3431687acdcc6c03664307a34dd939b9e3
          else
            if b < 3 then
              if c < 3 then
                if c < 1 then
                  0x14a5b931cbee416bc703e258a8b2977afccd782b1c8013be0019e79c183e90063ab07a338e5a46a11b575ae89162c0d8931111350462ead69dc5d81b51e6dc2336b6cb1cba8a52cd700171b8b126c0f14969781e295f5623a6604cd92c7
                else
                  if c < 2 then
                    0x248eecf6f1259871b7883e4b86282c79534ad3ef432729959704263c7830e7abb0373800b465a4cabe4d8d74ba619fb9f1cde1a8e82bf55944fb1870dace97e1f16edb865b1aa04d32ad04b8853d93b24e327e2b388c85b052f34cc48ee9
                  else
                    0x45a12656ed101980886e4ec5a6d1e0cb73904e9be99a490f68da1f26466ea11ecb68645ce640cd2270cc158cabccc8f3243aeae3d715d88f89f74ec8889a19853b3405ebded0c19160f862598f08ca7c78088d99ba0e24751d2faa12101
              else
                if c < 4 then
                  0x49ab70bda7b464443c0261c194169ad3d9f3c8ca4dcaf9e2f9f73fa02fe883e66b0694683dc7ecca90d8f5ec2a19d2e5035d6a2499e9ca4ce132d33a66ae15219039b3642213075b6adf9d4b82a67bebf3639bd9c17be73e55a39adbcec
                else
                  if c < 5 then
                    0x233ec2c1239dfc444890a073517dbe10b8aa01d20e9ad1cbf143581a47621148c2313ba79412b6da15169e622d65bd565e5061228b02e07b47642728136979e89f8a294cd5f8f3b1d68e604c49aa2e884a08dcc907067b89e0c451d3a5a4
                  else
                    0x29f061441df1ab90b82996aef17437dec73d6c29747b3e8ef2ba22afcc808920db9556d3522333580f7104b46d7795f8172124bb3e676c32ff029d5a52be675ca820a48fb29a76ccad0170f2e93b8f98a9297f003355c491ce11cca4a92c
            else
              if c < 2 then
                if c < 1 then
                  0x20c9dbb61de85700de8106ef1d681354b051f9cc211c269311cb07dd55ae68be1c533411761dd6b789f2347ebb49ac6a0f00ca3bd8f5e67c467cd8938c4e5160d60be02365da436ec186f96f135f26c2e41150540629774a149d1b2c241c
                else
                  0x901aeb2d8a5323936deeb10b461786845820413015c0006ce8c334e465b86a24a2fa0cd3b424d66ed3da1144c378ae4736246ab3393cc88549f268952945ccd1dd533a9c1259b65578689cabac02440be3cda48c0c64a8bd4a688183d76
              else
                if c < 3 then
                  0x3be1a4e2286cd34dcdf3b70dbb2d4a3cf252a1ec2f24e8584ab5a9dbba9c09070c5808c07ccdacdb7934085cced3d8ae5f75d26e6462fca6167b886b2e97aedc4a689152b74911d2b05ad3e501def8caad251a6635a98586ad1ded79f349
                else
                  if c < 4 then
                    0x1d08b55c016cb8522b700c20e057cd721eefc0d80d01d500979dadb1b6de6cd77c3700c3822d0e747c2f017c67b3550141aca2bb8ef122ccbf59f6101447e0eb24e938e0c1be753e87179c72b5cd8381a5c5160ec483926a4e8b310f865
                  else
                    0x1f3fcd363a4106ba866a451dcfd7692c58be8bbebd028aeb51d42eb4658f38454c2f9d97b94170a28f91514376b1adee77e50bd668fb3456752e0eaf0ef1016bdb8ece87c0c044d00a3e8a94b2080bc5a533d102264b4b4989c3103f1543
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0xbbac6996252622ae4342e432de0d6e5c232727ac731381202d336d6ee3166f7b494272065b19b35d141a0ae75ce2e0b2557a177907f22da4269c680213080c442600201ce63f42ed48daee36db979b786c35171a3e02515834c764c72c
                else
                  0x26ce9e304d3cdcdc905652696d4d6f233c1b51091743b4fa665ecccadf42edc3b2207955fbc36bd1edfed886b0b673b80fad8bcc3417561770c1115926ea161b879a1d9b72782dab12099934c318fc1831825e561f008a6fe6b658f0bec3
              else
                if c < 3 then
                  0xc42800ac3b006030344b57e1bdd9bdecc7f2fbcb4b0cd620005095b24c5f7821e6b1c0ee2efa3d5642256a7a42c68110b1e094c161644411da1d3594d104b052a21299e1bf1a9d574df9aa9aec9440e236e785c538334331102054f61ae
                else
                  0x93a1053758ea97e10cf33372bed2a3bb3a4cec99e9cb61d8f25e89f99bbd475f75c81aa38653839bf85a013a854834addb9baad76b5fb5d6e0d88b0c4af9f3010d5d199450395d65765eb37b96e819685a8f09c97c4b479b42586509b0c
            else
              if c < 1 then
                0x9c75ecc9eaefa3e2bf0dc7edbe0abf9d67571f195fca514e04883e79cebc82b23fa3edbcd32d00256fe21d9ee7474cd6028ea083d8c713a431b509ceaee790a4081249d15c34226cb85441f1724b4058dad30c566372e6cb2364fe03956
              else
                if c < 2 then
                  0x18804b6e327595872c11e425e2cf788947167ca98bd5e9fca3740aa31d2d108b40cc0adda729d6d48ce567cd37df910f3813901854d49f37551f6290932e1354d620d69fc01b2940430137185d76b51c5f2ab06f01d3b2db48d44330d752
                else
                  0x110e0d77157ab6ef312cb86f258134b3d81e7674def1b5e77089671061b049d225ad023351f3880d8c9927a6db2ea53d15c12d0bab11160593e8e5ec8feb1f30473285ec84de8bc595791717d1e76f70671ba7935dd37826d6a6705de82a
          else
            if b < 7 then
              if c < 1 then
                0x2d26c9c8dd57ac97d6b59d6648b4e20ea6da0361d5d1c5cfc32e6cf2d4d21567de4a02a47451cd9f2321bc7aed8f2c39f666d586fb09a99546d5af0803f0bb490793c30b90922bed94b06e512e4ab2cd20f6dfe33c0e4b976a298f2cd00
              else
                0x159b6b8280875078fecd68654fa2540eb35903ad105a6b5630deb490e917ee9d1e16a610b59cf020ba5b77e46d7585ea67eda66d4e141aa605d2c890566eca0734755c633d03aa08a09a67b104e5eddca62b9729e98b6a13b785f6355e8c
            else
              0x57105da2090895ead27c17e6d1fd6d23b5a79084afa0ed75732c89d639a949e8c88b399d52e4a887a9f5c6e08b3d77436227ade65549905f005e861116690d4cf0026d2878d7ad5a9715ecb699ee3acb49f32ac602e8951d0bb6a94211
      else
        if a < 11 then
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x184f8baf80bd433cb7fcbc36adc9df19308e496347bcf20da6940e990e429ae89d095c30d3c6434958475fcaeeb2bab62d968bea46195d22d7a18143e036b309274ae472b8316a7cb51288a98640781ee7fa595e0d0f5b77adeb8e011e0d
                else
                  if c < 2 then
                    0x322c380007522c765973349da49e75f2dfc6ce72a0d32328b6b9a78d52cdb6df963ac5a14c43c6a26c22de655a10048ce20b09da8484441fca94c5a24e49ad3e219753e8904063ea21b044c01bbad458a8ef18e897521d11d5e4333cac3
                  else
                    0xd69ecd90f910295d4c446d8d67913e369c9b6be3c0896b9b6db2e48b4c958085e746c63632a1435a02cda0f2d0c720ab646eaa25e829a81d387d279d35ee42a7bb26319faf85f26e817cb186b43b5042b7c9c52eca816b1bc4d399dc181
              else
                if c < 5 then
                  if c < 4 then
                    0x180c4ca02e49c34e4f0b18f645b46b99110b7596423878a7f9c8e386cd14435157aae2a9ce608c276f272e12ea5368a81a3c76eb0d09e43d9cb6b469d3d36c12cba31a7f4abcdae731a2b2d6da253459da2b8991f209f43328cd9f7b4293
                  else
                    0x1b6d2c3ac12e38b1da56e151e7b070342095f96ef690b210227dbd84002358ef1876c61c0bb1459c4491305ce8f0b6772c0615065d88d77e3e3953814b4041bbe0810867a2f9d076a8223ae0820d0eb0c944bed67422a744603334135701
                else
                  if c < 6 then
                    0x2ba733e4153c2ad039348f5db56bb6219b4b8c103e61ee6e038d83a2b963f6da331a3d123754e2b6549c45ee023be9ac58d14457a5c8651856060e28199e435d851d73e8aa8cb41e0267c4971f35dc19a334326eae698e82dbc27c8393c5
                  else
                    0x7688269e5f538b8472cbb231a18067a008cdc37ce0abf252100edb245808f326c9264433a60905e5e7a96cc7b814a88f5dcbd8b9cdd5fbabaad5894c3a69e51d002e8c4eace5e9a349f5a9d1445171098c6eb1db0188a014c519cea982e
            else
              if b < 2 then
                if c < 3 then
                  if c < 1 then
                    0x3987789dea9200993bc826c5726f5bfb1e1c84a446a937241b53202eead0625623398b176131aeafa158869623b2998b549974424cb49f479ec25e96e0d482da29e1e2d3457744e544d8a44c94a22eb77129c5c302818b8fe6bee15b3e19
                  else
                    if c < 2 then
                      0x8378e5640e31a092376356b269c9c546c9831b538a4cc110e0db4083a4c45b180492291853d28ef531dbb78825449e456b524194c0ba11b6ea1d4b20862c5e4426a099e4a588681daa4ae4987205fd8aa97b890b4063d19d9be40685e28
                    else
                      0x2a6c5f1f2ee890695b8afa8e47a3491977f12c70147148c9b06046798a433f30ed96b732dc3b2d80ceb0d7a3adf487b05a0fd1e56b5a17e2816c95ce33a45f6e5908c2ceb46485a5e9e6a8109a61a8c1a3b13c50291474f0ba3ebbe371c
                else
                  if c < 4 then
                    0x1d6f8ac6b213fc91ce2bd225ef4dd6cf688d370b4a99f1b0fb6e231930d1a07d2f2ce52bc64cd986d5e9bc8f2940c9e89458d3942954078044c7eb50091c20f7413c7050005e52831b4f99bbd9d72ca02cec318a4faf49a27dce1ff24677
                  else
                    if c < 5 then
                      0x2b74e6c022bb487711415d893372b04d5f79ba869a134ee409191d63cac45a6f78cfcf3cb523c292c3b230402cabd2d3e53400813903f52ea9c5665bdd1a04cabe39a915fbccb6f38a57bda74fb914f349800fad9ed1420b4ed96fba1292
                    else
                      0x25b70a382f469e4e7bc6e32b3bcf58f57091e1a06d14bb09346e29da01f357490b86307d05cae077834932610368988be521b0312de3e3be646ecad2472bb7a63ef15a7cd8486aed440fa37c6d0167ef5bc1d013cd664ae1c4e8de3c3552
              else
                if c < 2 then
                  if c < 1 then
                    0x3780561ca6c9a4f1954f3a39c5e295ee5160b0cfb11a62bd0e41cf14a43f04c11d1e69dd1a845d140b37648fc0b8d6a3b303b2561cf8bc3bcafa78f50e05adba73a855823ec90f33d1466b7b29873141f16e6c5478896b088904b88613e9
                  else
                    0x3aa096510584764e65eccb0dedb021a692794d545bc5a2397c404544bede223e88c33f9284121aca7311dd5a3d81b9fae6cc7e605718ba8d7eaf00cc7c5c6e2d1c30e8870cf60a06ac25dc00e0b63bd8abb2d3051504814b533d742aa6b6
                else
                  if c < 3 then
                    0x35e3548248eb6c4750074a323818a2f07f8b6aca22dd021ae5c9b2e3c0936e00285d72a5d36f8d432a9d7771ac0f1aa95025ae2389603ad434512a70a658155722fe251b1f1cb6dde2b6aae12a41e9226e7af0d579ea549e16d5b812ce58
                  else
                    if c < 4 then
                      0x11575bf1d6fe2925d101ca0770d470b98b94972094bce234281471398201db820c3c89ec75a2675c80adb310b75d247e8c11dee61f8a8848e87248a8aade7ac73b4a0dbd25c98604bc0bb4a1cb0beb85ef250752ee3a6bc8922c0b6d9ceb
                    else
                      0x20eb31274f96b2b59a8a7874cf4eef0a12a5de794d5203b4424b55e54fa684d4bbd49c2f15f02d08b860dd9a4b80153f2ca2f071679248507cd7016bc2b92a25d4a9ba1a8beb17c3b0cd6de6c2a703e3a3e2c30369ec321eeeabc7818236
          else
            if b < 5 then
              if b < 4 then
                if c < 2 then
                  if c < 1 then
                    0x28c7b086355ded4078d668ed99ceb70938729f0dda4887b8add24c5a1b5a6cdb366d84ca8c64e820ccd3635f009e1f3f277755b8b98be621620e6abab4dc0a3b5cc99ba3083beecbf6aaab578e742a2d757cf193ea19c7763eef1fbf3cb7
                  else
                    0x17bc281952f4224d26f4dd585dee9ac615cb33626a4b4592d3bad4bad3376a854acf47632e4b3065983330d6e58e2a8b4641eda52c28e3e968afd0a2017b339c42f0c40405825ac5d36d5f168e9e9adb97876171c1b1af158af701c8aa03
                else
                  if c < 3 then
                    0x1b845245824540c27b854b9a2a7a185ed688989810aee08268ae011e7a23190e6e431a6436b30d57e16f2aa87e4e30a23755157b761677dcc77a320165179a459c5b57468588a3a9005dfd99e2652f9457746264d5828616c36a1e6f31b5
                  else
                    0x21ab327a93a7ec56de1eac36bb59416811b555a93f289662bb3f0b6856511b69f53ced4de10b26aebb6c5e2f6491ce31a67ed38a4e71af513b120cb1abb7041c5af4108f42b532ecdb8b8e9f0b290d4d9c84c36945b852b127a820674a9b
              else
                if c < 1 then
                  0x1bd0784f7d054e80f2f8f02dee2cf883bfc3c39af55403920d5a8b4c292a0e58a1c9e0d56b2728f97d458a4e25c61c039b32846897c261b82d9b01e76f477502edfc2f389a8500f9693551e26c28cfccf9f5e2213181532ee372e67e1646
                else
                  if c < 2 then
                    0x1d662b5512b1db7ae404b18d727ea38ce75d738abcd535c0a3ba12aec631cb3e070a11e908625b607d3041416685e4c0df08b639e2f858778e035f8e474afa807ce05d758321a8c0b0606b158aec513c560d02c35dcb08a92327d899e077
                  else
                    0x99ed93137029d0da86b9c335f8232df4c3bc383c1784bb07ae47e93e037e13ab2b254eb427d67394384c1c7302b814f1c4c55bab67394adf2d136729edcaa5a1b980b8c584a8737866c2675a121dd90d78ad1a7c95c08172870d2ac1064
            else
              if b < 6 then
                if c < 1 then
                  0xb2e61dfe118f948914f123372af7762d6bc8f8e5ec84452c201a99ce5dd7bcb86d981b76b51ae452330ae3b2935ea2bdec16b48ed4700e08bddece37328f49a6fb1524a5e6a450032bd028b5ef07319533a34c293b24bc9ecf74c05c7e3
                else
                  0x23f2cbdac64161a043ae9ab8112637c36c3c93948dcc53add96cb7241180b2c2faf1d829e06b39964a3a5ef25ee6db52846d7eecc2f15201f274ecface386d46eecda0ea071a6191cc5a74d7a2512cecde94c697d5a9e0ada588a97a2619
              else
                0x25af4e4e426e1d6872951d045201786eaefc535d44314407493a6623769bb7bb3e75e13cc2c4c7acedae504a1c57e59badc6c2e76950c4901402a42204b4404491c19a9424a48634cd0292e9314035152465a2bf0b02d0d1355ee33171ca
        else
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0xf1b566d4fa4a2aa98a0657cdba22754d9623c65495c3920a2b82ee16bc2f013b84dc36e033a6df482bb35e3bee48e529c7ac29058768874c48cc0cdbaee3ac06dcb853d49432f9aab417d67e48b7a7b81761b6ade2bb6845b8a2d61b7e3
                else
                  if c < 2 then
                    0x17982daf5404c6894e17a28c29ed37d370ac83b4445dcf1e57efb4a554f3f706b940c804b83a844899a0e9b4bf2da80a702b21f9c3a2312cf42314b1405ef01f515225969bde103ef1eb4c6cc049909a1db7be50fba4d8425c8b07e56dc8
                  else
                    0x16c5e72edadd89dca1bbf376e3151eccb6ba25c00b1e4345053b11b032dbc1940274523301123cd8707c20b36861a90e5b7c844d1aa9c1d5f8a8b8ae84bb04243f7df84af50cdc6edcdc8cee3c33b0b63593ece351ddc3a56a858518dad9
              else
                if c < 4 then
                  0x3c8b6bb7813ef808ec55c91011f2e481ed2b33efb2eb0e43f50dfe580f9f23d0ad3c0b9e1f1982a77372107c3860507803ec7a6bee9e3ad0946dc536e2ef81f440ec1c3ead6dc2c2c49dd57a32db5c7e88a8aae8caf14b1e9957239f3536
                else
                  if c < 5 then
                    0x218f0e15ef7cc8759726f046f5317d843247e64d993488726cdcce17e412b9a2807b32a1c6252476d05697874d809d45e38a1a0b5d575098d1d354c8b1cccd4c959a55cfc36a0743dc8c13bbd90a8c6a11e5b75d282a84fa98391b15172c
                  else
                    0x2e2b14b9d487382e5e312f9e921f4baf60a823d4ede3c807dfb02ca362c415a9391b54f638216a16f160a3242ac6bba62663cbe70024426a7bcd4168e7d44362e31a47150ccf44834b1525293428820679789484869465ca0f11f9649321
            else
              if b < 2 then
                if c < 2 then
                  if c < 1 then
                    0x37895d5010879e6f4f25aa0619104cf531f344cadae08b71c125eb9629ca0ab306887e412af208e0209ac390b86b153e5c20c5796ad784704aaf6f1f2f40571f44ae080713ebe00a0475c9ad6c28a744f4526255628127169b57c362ad14
                  else
                    0x1adcc8ba0e08a4d60e5a2d4a9c7004692fa44e856c9027887733102955c3b45f1e5672755ac0ed03e4dd9a3de8e20bbb541af3f77c833cd858893f9e21ba53610b33eb608ba3cee10ae1ea5a2ac08017323c1749697e517200c03b3b3c46
                else
                  if c < 3 then
                    0x1894ede100271472305014dcb4e767b776c19109283a26788b51997546060895d75928f3ad749b4431398d5a57872605216ea96ae2302840f815774da5a66652f325ad6087a3c365339d1a49b4f6e5d7c9011623b8ba21ab9283ee80e6f8
                  else
                    if c < 4 then
                      0x45a3857d0a2c5c514752924f60c3de1f0f65e76e0b321ba89182b8711ca72c5932a1b74da0852f03a4cc9ac9f0026e5dfc899eddaa69eacf39d0e29af0eaa9dda09fb68b41bc470c7cb58fa54cdf38dc0a029f03b021dc57f64721d1c6e
                    else
                      0x32022df4192b876195c4288eb9b09d699aab1ce1d3a69867a03b29473e208d0663388786cd7129d9787c87db4454ea51c1658d275d7874f23367b874a5355177eaa80c554593443c52e9ec5f45c946bf6d9a482c0a1619522f88d822821c
              else
                if c < 2 then
                  if c < 1 then
                    0xd64d526aed85f27b6a7c44cacbb9b8e3eb4c33d61efddc69cdd4ac8de2e6b0010aba129a24f948973ac5e2a1393d12a94810c39c453359d27cf6f280f0724c036b163836de9ebcb38326e6541514a899bc0c2ed2b4fbd0d80daafe648b0
                  else
                    0x1f0f0acc75b7031d3d1004888590195f2eb363f22354328d38af8347ebc32f81d59db0189826c741d373553c0125d03c5a9c631ae1b8358588cd61664ee40b00e02e225d05db52d18982cbeeeb2e77ec5251b2138408ce6581f84b590ea1
                else
                  if c < 3 then
                    0x14e451e78c40058837cd9849ee54b267c8816a893022154c75912f063bb49d9643065531e5b08dc7ba385949399961ca0b4f98a0c1337bc22b102af99aafb70a338c0d51376489986dc21dba223ae83aabaf7646c2e370459f941c07c0a1
                  else
                    0x46dea2b91310f0faaa2f2b0ba334e955af79c578d2e8904a1abac640630bc813c0a5dea933d2bd7e2fb32891b8b9a842d9edb4e393926a30b7537a00bb46c9ce367d738d3aa91c76298c4332c92c3753bb6c1f6f69a22f864ddb5969364
          else
            if b < 4 then
              if c < 1 then
                0x3c4e249b7f309618ab4bbe929725cf02f0ad8ebca55ce0bf1049c38b1de0ef6651cd940d339c9ec76ca376293c94ae5d9478061469f48dacc38502fd27db08ec5f523a20ee6590d0bc22c5db58ee20486248c82cfb9dcca06f3363a55025
              else
                if c < 2 then
                  0x1ed6196d8450accc67a30c45b19362c72b0137287742727d45ca0ee342c7a0a6c4802d3338dcfa4da4abac3c0e771ac3ae19e8125fad061e51ef39c18464be0aaa7c43a2cded29c7e27a9a5ea310825a4199eed80371961cb8acadda1931
                else
                  0x16b51cc2eca1ad7aacec81c6f72189786b5b4eddcc65bb6aec607a5905c66634e440f2e6566639c0acf35f3696dfce6a58d4260a06c860ca19fc98809ee9881a78a1e8db0ad04a88a6c186c114307575923ad3a1f69f93088998f9734d07
            else
              if b < 5 then
                if c < 1 then
                  0x5dc11e7768c2d1d27943b2d0d7e59f38cbb389476a410802952a8d717bc955c5bb3ccf5b4f1113a16c95f40c3795fab73906bd2076a936d3d55bb975eef12d4d53b1ad5886028b6145f10c352b839daee2e7c148a9e553b591d40adb78c
                else
                  0x28ec3e343ef4d4d221a866fb24086d21a56d0540453b1c3c697d2184456eac13b88e5e82d32e7b48a6d6f37a6b17686489e74833bd45d0d9c86fbcb03575f72fc6f8f00ca0a526a2076c5c67a35dfcf1fb241911dd4cfbc243182d29a035
              else
                0x4061dd8059737d659a286abcc33a667223d75db11efad21c0b97bf59923dc646728728388d1fe84ec6dde6ede80f11600721d311854f9839bdec00c8d13a312d34d1472ded3c225652476d781cddf0db649872de6bf9eb1a161756949af
  else
    if a < 14 then
      if a < 13 then
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x38a738f4dc2538ac4579a3ab1b333ecd1de6aaa86edee4b89f7e8e0a446cb63554a698fa025c1b77f3675a2f532a9a5ae5a219e9471b03663a35c11cdfd9c401c669dba727b142ba15174b9909ce5d1e33bc116475021c8dea7995671451
              else
                0x301873d13617b86ac7106ca738305777c589af20c6d57af207577342be96ccaa109528fb836d53e4b5c8e64f38d6aeeec0d94eb4406f1c921cf5cd725ce83a826dbea10941410a36ef4d8649ef68d5e1b39f7d18910483c4b499d12e1437
            else
              if c < 3 then
                0x1a2621483aaae72f6e92603ec209fab46899f2282ee3a4ade58208984810170e82e97c9e39d988184af715a1178723197714921ef3425829faa008adf57a7bb6d453fbb836ccd675ed11a6ae67a674c032b321d3d34e0003cc15690243ba
              else
                if c < 4 then
                  0x1fa36a5f7179a556ae5700bbaea29ef0e0ae289613b5e3b6620a10438949b731f9d5906d1a29c86d25aad25b1cd345d470e6d505b53e26e51c35a15526a608ed84ac415b29728a05c0cd3d9e2221da0bb66be2e38917cf1f2225622dbe4a
                else
                  0x58d73df5463918a991a1e993a118b1c5ae55b3586c066897296e94aeab95817762f2165e9bf1848d9c32a6950c1ed8405924abaf08c3193bc484dd0637ae85f3b43a49c39c504452d8d37a9ae8dc5e708527a8256d55afae5bb13aeb3de
          else
            if c < 2 then
              if c < 1 then
                0x15c984213b18c346a664619dc28a7b5ba8cd7b2b8929c457b839c3b0377f3b3cf29923a2206814677a43e58bc6d9be6aaaccb688bde3aca4b7225eac74aeac5ad0b6d73734aeab0b3327a66dc1f210827ceea34a3b7ea2ed9b16cf8f4af1
              else
                0xc37c0455e1c32212f809a55af2f8e515a90cc0e8c1218af73624f300342e72327485bd2242f90654bcf3d40997c4123386914aedeecabeb2f0eafd518461185ed6fb4cdbde9431d10960a3406a741cb9ae496dcf4b93f36921b351abdd
            else
              if c < 3 then
                0x119341f1c92a067a781c788e3bd940d316814639ddf4e0f15a6a3c919ebc12582911b1132aab2599f35601340f244ca7a1c88ea80b749702f5d83522e2aa5f01ab4906ee4eb01d35aac063f4d153a9581c5429aec17d08722b549ba81e20
              else
                0x85c50d57ab462258d78282c9457c4332105715cbc1541e7b43d54ee6414bae6345b7ed426a2a2984f28d5d29e3b43b9842ef5798cd60d2eda495a8106043080e9d9c461ca7450b11e5c09195e2daf1772d5cad563ad90bcc094e213ae97
        else
          if b < 3 then
            if c < 1 then
              0x388cfd704a77a34a3b28a507036aadf8674187aecdc8410c2662eee542aec8dcebf3bc56c0503df34afa8b8cda656a4121275adba508c5e9c4298ad9bab1e7c4d6b6c0c78da297a395b110162f903aeca5e40209300e5847b69d996ac6e4
            else
              if c < 2 then
                0x9abb0b534ccf6cc9319920977c1c9457b2be59f284c6eea0d9a9d1e952eca1a10c4b1d619464df49b82f88dee1599de4965d991581a73589c46a1055302e834282c6230f24dc0a8a301eb218168f36598620409f79b2b49799c1070d8dc
              else
                0x33ecd8eea2392a5e0170ae86b3a2181e4e0c4b59f6c796470de792c6558cc703b0f3c44bd4b159a31d1035433d0cb080a2a572cc826d090b00319a469e6abbc992a53c3686364d6e90939ae4134ae16fa94cad14f2b84a30cc3dabdfa788
          else
            if b < 4 then
              if c < 1 then
                0x3ae68604ba5a554042baf79a209cd17151120a0beb4339ab411d190c16e1f3ce102224f75a8b4329980e9a32a12de4bab356b3f3a107c52a5a50fbc021842c6f45ade57491690d56649eb59dae51b9196ae2d6b0211a9548601784c48b
              else
                0x27652d164501c147817b425ae5c08223197bce151020e204a65b2716a1b7f267552e305424277ac4061087cc098031fcca668ca7c675de9d3211a4fe9468d29243c3e3b5a397bb85bc25a971ee1965bb15873a345d90a9b4651e11d5864e
            else
              0x34976653d6e919a81c91e9f46832a95fcee25eec734623510041066b6f9dd5aba00cb4b814088d26ad996e8d78c19cf39526d895e072b80f281a4dbecc336bb2b712066646847cbb1980e4ad38666ea048d677ac26a9391394078d13a826
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x3044918be6b4b76b5e5fada690747b313cfe19eb416c72e0e61082df467d58e203f20d8eaae91d0a2cb777b7ba0a37ae5588e743b4b225815073ac9b68de3f0519b0237a43e17504e361a2d005fd85056a1801c063b8db6e55cbc4233ee9
              else
                0x2fbc481c810e5cc787f71e3816a506cc412aea39400724e5dfa168152d122fe6c2d7e715957f87f25a01d2558eabc244647b9657ee21e412db64002a9715d51bce0b0e43bdb2e2e51432c0a2954672e5f919d5352669cda7619151e50729
            else
              if c < 3 then
                0x89a9b720dc95abd01a7a27815294d727fb5cead8914ac8c852a1a601e35dad2773cdb03632077695205c62cc57a20d07b7f7a802e859f05b1182b2493c6eedc9aca548c20852eb7a510ec9287aab1dae3afddedd9bc635ebf12d2d49dc0
              else
                0x1c19af3212910250712f3d02af2ea17bd88397bee809ee5a6d85305f1ba4041a8ad95c98afd1e118d4d128e45a4aba35d5341a32d134a143914c12936695c05fd9803c242997106b87349610f0f0288d3d0b81a57b7e3915826edc811ab3
          else
            if c < 1 then
              0x9902d0c3a7ea768cbb7698ed39cbd8b68fe266cb59b46226431c2ca0200ede4fde89dfa1adc898fc4fc5096a18f390a1035897697a89cdd23ad230e6d18c5c59379fac30263148716d25d11b8c53772cd0adc371018fc57a6f586434e87
            else
              if c < 2 then
                0x108340762a8b4b307d464967225674687b21760db269f2970f86a911531ef4d2db59e7cb43c1f6a44c7e398eef2c359996313d473f896bb048df19a62c934b787cfe0c5540dc174e5e8c176b301d479f4689258c41dc356b95fd53510cd5
              else
                0x273553fa172cdf5b572ff0571d24ab6ce564790a7f3cca8a5180580319f9c5020728ae8a00515d4b77b3f9265bac0da09b2a62f2ddf0c9e80e6c8d5024d12156e4f1448d011201906c9ca84e1430a4209c7b5390b7552b1c808894707c2a
        else
          if b < 3 then
            if c < 1 then
              0xf489c74cacce9dd3a574030835e02acb4e30c0ae734e8b1765e94488469465d3f09a5d5a4cee62a4d41f4256133a878652b02d27da4c02b4ce7cadad7b6ac841909059dd070618d694d87122b96b355cc88c7752d14c8366b4e4b1e6cb8
            else
              0x2a10c1932cc79e34004e80050e4714f93fb89a2ac6917988b90bc875905d928082024c780aa87417087849984d66ea56ca198d407051e4614284786634d9333a68a54f947739d97bbc44e2547c654a8504e3182b87579361321e5111be13
          else
            0x23a34c20a6b6e39444aa2e2cc0122e6e6d688b719c68487b3356d1055249f7474a00eb85068aedc0a711d7d13bb8296e14456904a5354348198c969931a81eba9bc779eda551671978c4365c2c7c49989df1784d14e256f93f0816299bbc
    else
      if a < 15 then
        if b < 1 then
          if c < 1 then
            0x41771c39bace598c60991779b851747dc67f4386ee0d3c46750c3b09cf6899474d2193a923642394d8ab3b27005306b16b9c44aa2d0a36ba946c09d808fa701b0f19540ed4992b43a07b56896d6a639fa2630c75d2009c8af27f9034480
          else
            if c < 2 then
              0x1bc98354199503ba9bd49d43a6a13e8a2e3e4454d09781c27189ce18c10ca2accb6da024accf1816ef82a71d2ae314829aee5d823acba62a6a8536d93648e3c0b48917d607416139a1e24b1be87ae5a52c14bc21c7c0210fdba9d9bb6871
            else
              0x163627085a64701423af14889d31f3abac760720fc6a8cb1955e7d12edf1382ae7ebb7b0ba9b65eadf709291c4b12b6d24009eeb51aa1ae043baa6af2e568d13c641b3df690879907534f724242be0ed8d917e7beedafa0c1246251377c2
        else
          if b < 2 then
            if c < 1 then
              0x3296680cf1bb9b654ec3614558532973dd39f8aea826c66168f03d429f8d2a25e72caa9166430eb0495a4ccf9f1f0c2cd16abe0c5a975d013eaa0b9bac0aa376943c5487cab954b9c92407376c6d4168946d5996dfc3aa02ac0c2d0bb5da
            else
              0x1d2983ed9047f69df0ba5d02dff2f495716e432e95e69278e7c91c8804fdcfb93b71288d6253328ab91e99ed98d4bc9d9573b30895d613add4f28cab471ae45e303841383038ad3979ce697694de2321b571b41772429e1830560b9a3afb
          else
            0x1c68be745ec5f85c7e8cd992ae8214d2cdbcf473c7f1cde1db94fb2d7de7f5e7033618818c0f728ab670393c68829346494dd5c271e3932299f7898162159a72a2821a3e146ace7a850a21050a2d419cb2e57dda7704faf463a7ae887d8b
      else
        if a < 16 then
          if b < 1 then
            if c < 1 then
              0x187649b001c6c997012968466603a85d7ebe2896e7d34c86c2a097761066bca1254eede42d3f60c11ecb2af3206a98558da4260390a435e728cc812b76c8c403a2575141c94cc34c89d3623c2933074b6f2bae1d9b90b631bb1dd74c6e9a
            else
              0x3bcc97e4161a21c2ba36b59323147394253e744182330dbbf4ace26a97ad8ec171e76f17cd9c874d1ef705da0cf62d12e7eb50d92d7d07884d75e36b5de4d872294882bf6ced0935c7c6271ad2551a77004be2f502f33d0837780a326f38
          else
            0x37b93b76adce523ac5c7a19a68d913a8df7c2bc2b7d237a3ed1b6252546dddd894cdc652b9725af2cfa698ce48733db7931dbb2728881349e995368d863e242f1b607a3d4606e2a3f97ca967e6e88194c151d5bc0ca8c18582598370b2f8
        else
          0x2da69d56a832d509c4c28d9a0e50d8fa860a0cbef59bbe235fd894693e1aee54315acd4801cac4a281e47b75f1ad3482693255a3b037f7b606117df430994d4ee952ac7f0be6b71259a8ea4421db78b49576312c55917b1350ff120770a7

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 2624)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1312)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 656)) &&& 0xffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 328)) &&& 0xffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 164)) &&& 0xffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 82)) &&& 0xfff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff000000000000000000003ffc00000000000000000000fff
  let x := (x ||| (x <<< 41)) &&& 0x3f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f00000000007e0000000000fc0000000001f80000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 61 47 63 2199023255551 125 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 44 :=
  certifiedLie 61 47 63 2199023255551 125 pick data valid

#print axioms TasakaFour.Packed.N044.iso
end TasakaFour.Packed.N044
