import FourLieCertificate

/-! Kernel-checked witness for weight 46. -/
namespace TasakaFour.Packed.N046
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 17 :=
  if i < 73 then
    if i < 36 then
      if i < 18 then
        if i < 9 then
          if i < 4 then
            if i < 2 then
              if i < 1 then
                ⟨0,1,0,16,rfl⟩
              else
                ⟨0,1,1,15,rfl⟩
            else
              if i < 3 then
                ⟨0,1,2,14,rfl⟩
              else
                ⟨0,1,3,13,rfl⟩
          else
            if i < 6 then
              if i < 5 then
                ⟨0,1,4,12,rfl⟩
              else
                ⟨0,1,5,11,rfl⟩
            else
              if i < 7 then
                ⟨0,1,6,10,rfl⟩
              else
                if i < 8 then
                  ⟨0,1,7,9,rfl⟩
                else
                  ⟨0,1,8,8,rfl⟩
        else
          if i < 13 then
            if i < 11 then
              if i < 10 then
                ⟨0,1,9,7,rfl⟩
              else
                ⟨0,1,10,6,rfl⟩
            else
              if i < 12 then
                ⟨0,1,11,5,rfl⟩
              else
                ⟨0,1,12,4,rfl⟩
          else
            if i < 15 then
              if i < 14 then
                ⟨0,1,13,3,rfl⟩
              else
                ⟨0,1,14,2,rfl⟩
            else
              if i < 16 then
                ⟨0,2,0,15,rfl⟩
              else
                if i < 17 then
                  ⟨0,2,1,14,rfl⟩
                else
                  ⟨0,2,2,13,rfl⟩
      else
        if i < 27 then
          if i < 22 then
            if i < 20 then
              if i < 19 then
                ⟨0,2,3,12,rfl⟩
              else
                ⟨0,2,4,11,rfl⟩
            else
              if i < 21 then
                ⟨0,2,5,10,rfl⟩
              else
                ⟨0,2,6,9,rfl⟩
          else
            if i < 24 then
              if i < 23 then
                ⟨0,2,7,8,rfl⟩
              else
                ⟨0,2,8,7,rfl⟩
            else
              if i < 25 then
                ⟨0,2,9,6,rfl⟩
              else
                if i < 26 then
                  ⟨0,2,10,5,rfl⟩
                else
                  ⟨0,2,11,4,rfl⟩
        else
          if i < 31 then
            if i < 29 then
              if i < 28 then
                ⟨0,2,12,3,rfl⟩
              else
                ⟨0,3,1,13,rfl⟩
            else
              if i < 30 then
                ⟨0,3,2,12,rfl⟩
              else
                ⟨0,3,3,11,rfl⟩
          else
            if i < 33 then
              if i < 32 then
                ⟨0,3,4,10,rfl⟩
              else
                ⟨0,3,5,9,rfl⟩
            else
              if i < 34 then
                ⟨0,3,6,8,rfl⟩
              else
                if i < 35 then
                  ⟨0,3,7,7,rfl⟩
                else
                  ⟨0,3,8,6,rfl⟩
    else
      if i < 54 then
        if i < 45 then
          if i < 40 then
            if i < 38 then
              if i < 37 then
                ⟨0,3,9,5,rfl⟩
              else
                ⟨0,3,10,4,rfl⟩
            else
              if i < 39 then
                ⟨0,3,11,3,rfl⟩
              else
                ⟨0,3,12,2,rfl⟩
          else
            if i < 42 then
              if i < 41 then
                ⟨0,4,0,13,rfl⟩
              else
                ⟨0,4,1,12,rfl⟩
            else
              if i < 43 then
                ⟨0,4,2,11,rfl⟩
              else
                if i < 44 then
                  ⟨0,4,3,10,rfl⟩
                else
                  ⟨0,4,4,9,rfl⟩
        else
          if i < 49 then
            if i < 47 then
              if i < 46 then
                ⟨0,4,5,8,rfl⟩
              else
                ⟨0,4,6,7,rfl⟩
            else
              if i < 48 then
                ⟨0,4,7,6,rfl⟩
              else
                ⟨0,4,8,5,rfl⟩
          else
            if i < 51 then
              if i < 50 then
                ⟨0,4,9,4,rfl⟩
              else
                ⟨0,4,10,3,rfl⟩
            else
              if i < 52 then
                ⟨0,4,11,2,rfl⟩
              else
                if i < 53 then
                  ⟨0,5,1,11,rfl⟩
                else
                  ⟨0,5,2,10,rfl⟩
      else
        if i < 63 then
          if i < 58 then
            if i < 56 then
              if i < 55 then
                ⟨0,5,3,9,rfl⟩
              else
                ⟨0,5,4,8,rfl⟩
            else
              if i < 57 then
                ⟨0,5,5,7,rfl⟩
              else
                ⟨0,5,6,6,rfl⟩
          else
            if i < 60 then
              if i < 59 then
                ⟨0,5,7,5,rfl⟩
              else
                ⟨0,5,8,4,rfl⟩
            else
              if i < 61 then
                ⟨0,5,9,3,rfl⟩
              else
                if i < 62 then
                  ⟨0,5,10,2,rfl⟩
                else
                  ⟨0,6,1,10,rfl⟩
        else
          if i < 68 then
            if i < 65 then
              if i < 64 then
                ⟨0,6,2,9,rfl⟩
              else
                ⟨0,6,3,8,rfl⟩
            else
              if i < 66 then
                ⟨0,6,4,7,rfl⟩
              else
                if i < 67 then
                  ⟨0,6,5,6,rfl⟩
                else
                  ⟨0,6,6,5,rfl⟩
          else
            if i < 70 then
              if i < 69 then
                ⟨0,6,7,4,rfl⟩
              else
                ⟨0,6,8,3,rfl⟩
            else
              if i < 71 then
                ⟨0,6,9,2,rfl⟩
              else
                if i < 72 then
                  ⟨0,7,1,9,rfl⟩
                else
                  ⟨0,7,2,8,rfl⟩
  else
    if i < 110 then
      if i < 91 then
        if i < 82 then
          if i < 77 then
            if i < 75 then
              if i < 74 then
                ⟨0,7,3,7,rfl⟩
              else
                ⟨0,7,4,6,rfl⟩
            else
              if i < 76 then
                ⟨0,7,5,5,rfl⟩
              else
                ⟨0,7,6,4,rfl⟩
          else
            if i < 79 then
              if i < 78 then
                ⟨0,7,7,3,rfl⟩
              else
                ⟨0,7,8,2,rfl⟩
            else
              if i < 80 then
                ⟨0,7,10,0,rfl⟩
              else
                if i < 81 then
                  ⟨0,8,2,7,rfl⟩
                else
                  ⟨0,8,3,6,rfl⟩
        else
          if i < 86 then
            if i < 84 then
              if i < 83 then
                ⟨0,8,4,5,rfl⟩
              else
                ⟨0,8,5,4,rfl⟩
            else
              if i < 85 then
                ⟨0,8,6,3,rfl⟩
              else
                ⟨0,8,7,2,rfl⟩
          else
            if i < 88 then
              if i < 87 then
                ⟨0,9,2,6,rfl⟩
              else
                ⟨0,9,3,5,rfl⟩
            else
              if i < 89 then
                ⟨0,9,4,4,rfl⟩
              else
                if i < 90 then
                  ⟨0,9,5,3,rfl⟩
                else
                  ⟨0,9,6,2,rfl⟩
      else
        if i < 100 then
          if i < 95 then
            if i < 93 then
              if i < 92 then
                ⟨0,10,0,7,rfl⟩
              else
                ⟨0,10,2,5,rfl⟩
            else
              if i < 94 then
                ⟨0,10,3,4,rfl⟩
              else
                ⟨0,10,4,3,rfl⟩
          else
            if i < 97 then
              if i < 96 then
                ⟨0,10,5,2,rfl⟩
              else
                ⟨0,11,2,4,rfl⟩
            else
              if i < 98 then
                ⟨0,11,3,3,rfl⟩
              else
                if i < 99 then
                  ⟨0,11,4,2,rfl⟩
                else
                  ⟨0,12,2,3,rfl⟩
        else
          if i < 105 then
            if i < 102 then
              if i < 101 then
                ⟨1,3,1,12,rfl⟩
              else
                ⟨1,3,2,11,rfl⟩
            else
              if i < 103 then
                ⟨1,3,3,10,rfl⟩
              else
                if i < 104 then
                  ⟨1,3,4,9,rfl⟩
                else
                  ⟨1,3,5,8,rfl⟩
          else
            if i < 107 then
              if i < 106 then
                ⟨1,3,6,7,rfl⟩
              else
                ⟨1,3,7,6,rfl⟩
            else
              if i < 108 then
                ⟨1,3,8,5,rfl⟩
              else
                if i < 109 then
                  ⟨1,3,9,4,rfl⟩
                else
                  ⟨1,3,10,3,rfl⟩
    else
      if i < 128 then
        if i < 119 then
          if i < 114 then
            if i < 112 then
              if i < 111 then
                ⟨1,4,2,10,rfl⟩
              else
                ⟨1,4,3,9,rfl⟩
            else
              if i < 113 then
                ⟨1,4,4,8,rfl⟩
              else
                ⟨1,4,5,7,rfl⟩
          else
            if i < 116 then
              if i < 115 then
                ⟨1,4,6,6,rfl⟩
              else
                ⟨1,4,7,5,rfl⟩
            else
              if i < 117 then
                ⟨1,4,8,4,rfl⟩
              else
                if i < 118 then
                  ⟨1,4,9,3,rfl⟩
                else
                  ⟨1,5,2,9,rfl⟩
        else
          if i < 123 then
            if i < 121 then
              if i < 120 then
                ⟨1,5,3,8,rfl⟩
              else
                ⟨1,5,4,7,rfl⟩
            else
              if i < 122 then
                ⟨1,5,5,6,rfl⟩
              else
                ⟨1,5,6,5,rfl⟩
          else
            if i < 125 then
              if i < 124 then
                ⟨1,5,7,4,rfl⟩
              else
                ⟨1,5,8,3,rfl⟩
            else
              if i < 126 then
                ⟨1,6,2,8,rfl⟩
              else
                if i < 127 then
                  ⟨1,6,3,7,rfl⟩
                else
                  ⟨1,6,4,6,rfl⟩
      else
        if i < 137 then
          if i < 132 then
            if i < 130 then
              if i < 129 then
                ⟨1,6,5,5,rfl⟩
              else
                ⟨1,6,6,4,rfl⟩
            else
              if i < 131 then
                ⟨1,6,7,3,rfl⟩
              else
                ⟨1,6,8,2,rfl⟩
          else
            if i < 134 then
              if i < 133 then
                ⟨1,7,3,6,rfl⟩
              else
                ⟨1,7,4,5,rfl⟩
            else
              if i < 135 then
                ⟨1,7,5,4,rfl⟩
              else
                if i < 136 then
                  ⟨1,7,6,3,rfl⟩
                else
                  ⟨1,8,2,6,rfl⟩
        else
          if i < 142 then
            if i < 139 then
              if i < 138 then
                ⟨1,8,3,5,rfl⟩
              else
                ⟨1,8,4,4,rfl⟩
            else
              if i < 140 then
                ⟨1,8,5,3,rfl⟩
              else
                if i < 141 then
                  ⟨1,9,3,4,rfl⟩
                else
                  ⟨2,5,3,7,rfl⟩
          else
            if i < 144 then
              if i < 143 then
                ⟨2,5,4,6,rfl⟩
              else
                ⟨2,5,5,5,rfl⟩
            else
              if i < 145 then
                ⟨2,5,6,4,rfl⟩
              else
                if i < 146 then
                  ⟨2,5,7,3,rfl⟩
                else
                  ⟨2,6,4,5,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 13 then
    if a < 10 then
      if a < 9 then
        0x0
      else
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 8 then
                0x0
              else
                0x5e270f254000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x0
          else
            if b < 3 then
              if c < 4 then
                if c < 2 then
                  0x0
                else
                  if c < 3 then
                    0x2294249d9664137973574a665c30c18c5d174e4684164929e16a62e529818a34549294045f4d230a0a08db652a5100128760b6601c370ca2a0242177900cc35b26a64252a3224207567832973e555784511aa1d69ea82aa814d61e7906e325386720e8de81654e586a4c29f9933d0
                  else
                    0x85aa81a35f81f71b2aaa5f58f45665194e68d2d00da0179da95d54b39c3cc29311299c4824607d979b5299941004696800932904203aa58706a3c53de450959a0d60d4a1aa361e3064924da99869071b0206a86566a10106d20860a661a9939cd6de3d5a9f6a89c93d85e38d119a
              else
                if c < 5 then
                  0x294954c66ce9623dd69a7d52239140262d68cba249d76ca39a8419e43e5aa234f4868659e20d58115c45e74dc1e072459e7d00007d94aa0575969c80a128135b1ce8d041a41685e11ea4b06048126825218d60841644020045025a1cb74e3e01116a80668c95655069132223c7112
                else
                  if c < 6 then
                    0x279cc98271a81841e08756268a1607a1597795581a663a629964669b3838ea4db68e5025189146889820cc0598aa0c44cc6e80835d44926cb4cf9284222441530658df2e670264a29c14b28f2cd70870e01c21060b9e439ea0b79a02aa0c7233e514f38394f71ca1959138e4c304c
                  else
                    0x1f1002211688c43a96dea260aa1616197837473c579e19061e8df59e3d368744a20f0e0a635da7e54d065c3854519d6681a8559d6d75c36889883e8aa52193e55cf24a39e8cb046a93a0a7987d701898a85580c00e813653a9b3d47db91a623097a9aa4ba8e04960e6982c324f2a3
            else
              if c < 3 then
                if c < 1 then
                  0x1d3d635721f18a78745512a0048cf15594130daa41a76cc9d21407d08cc6da7105534e08db88344d1e46c272054ba4a9ea008304301a9b1e53e10d30422d220f7d47121e38ea65429c08029e4146064e425278e1db58f9a92833ca9aa98b5a161892a0dd61f8e8a1f4a39987e25d8
                else
                  if c < 2 then
                    0x1070b8284c63e41aa11f98905d64b2cd20b145a492dc5dc4536a39c840c80c9c68481283da28e3215e86c898709d52968f04744e90526a7586052e150b5a871da4d59f2ce5e3785212648646548616a25a8b0450d292136249844f5ca30005c6a662579b6107472a461a7602209cd
                  else
                    0xc7478535c9011a4e6618ce14f414a638a44453c958c4e00c026080da8050522440b42919726085129e7256852879dd2803430d52d212490384f2de94e6810a1a046213084076a14db41678d4280135874256184903940827c72857651838821aa60a0a239261b58e1e794a141207
              else
                if c < 4 then
                  0x1a846862849312059268995a5c1837402816612e84106aa8d671f29e7c041a5043c981d20b9c641a75d30e7e55499c979ea0049c10da017201926545e46814995de842aa48071227546810980c351152838c7521206605ca9d53121424672dc1666c97c271c217446a063691d24c6
                else
                  if c < 5 then
                    0x1688a35910885b2db5d34155d74d79e142239c65244e19b997a4b3a90a80cc1e87aa4a96dc9d0a00a808847c17832810d056721ca9298ea26199a055252511e69826503dd7420d58a050c683956507a0e49b0dc0837aa9481de4460df3901cca6554768498455a25c8e2583765881
                  else
                    0x1ea1356758111a40425d56106074c64b6c304f3a86ca89e1169c360f6166cc88e2e942329500090364431825a4d692585e2cb8e084302878fa847d94daaa96a289865376464a7e846695f3898414195691474506507920d759f06a3452d051d9a274440d4024a41da6e320001c015
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0x58454e8cd8c4249a933c915a9593275e469301855e95742a2411c99a492416231ca8d4c51046a116685e39b786a4e0e1a9f01d01f4877e8a2969fa433e66de46305e1a82cc81280a6506420cd25b96788461c14014ca965002de6dd7698247958806294062900853146de750a47
                else
                  0x1269d4212207140276c69669860c16934c434492124b41614d946aa8a006c69657a199328b20882a3533a16123991aa3574c51ce5501d65892970c20821dc7c69120998ea2cb2446dd14a38402780240428669d154a628e9615a1d2224850db968729a1d40e043a8b0593a41e54ea
              else
                if c < 3 then
                  0xc5c92479d2954a631c50925d2788460141a1a4d988961a029a0271b69706212a69b00981c61155171294365508f59335345108b54a0943509d23067594cc64324660d0de84e2c29445a214139d3c38d058154052a79759c79128e1a51dd1a97c92e450455c0647098c60a3357990
                else
                  if c < 4 then
                    0xf8dc9016522199062d161f70b2db91e689121a660210e56df10b8ea3431047d631e22291a9146a59a880231f5893678a52e67565a39244583a275590a38024f2409628224d698451c95a6452979e67164550d79c47564d688690f2d18130e61d77ea823306623a8e5934458244c1
                  else
                    0x2852459a600a43db861a8ca66aa81519934d18918986d04441e5a011cf25144a62a94a2d11d589e72081b2e39a458e3167dc3543e30e08561dc5052e55950d135011f907355a95516895a4a6901956562da2e83825a89a03c1a296e68278c51d56971564815e209a521a909c61c4
            else
              if c < 2 then
                if c < 1 then
                  0x1782a6969cb5281050a36c2a522cc9a74d451534a2543e34d9a4e3e220871a759690591a6a8c56a475b7461989ce94a81621338020264855169a08d6e55601032a70e57c048614c0e594974c061548912a54a5e42316278862191c5e67682443c31d056a51a2d86db2a91521906d8
                else
                  0x17a9b44045045906154b85e4261a09078e795405488681268a3cb66520e16a6d6a0f6032cf5240c26d9345a5e9c27585c68d25006243e04281db8cfa2729734d5dc9938832234596664857444859676cb7d384589a6594672140d664048071f2aa564aa602399450344d7db609588
              else
                if c < 3 then
                  0x778d91fa63743947925667a8059d0c55423548dc56924c020164398aaa8c26cba0b4c398314e70730d31a00b8d24480527a601e8983667244609d260aa5002939b89c95e086569263a193a92e47d025a1dc7156589463a83c93c731aa631c206241536304b041402a63857721926
                else
                  0xd9ea2118cd4aa7526410a01a989285e79c8900c69593a478a45666266471f4da4c884ca9da0d7619c641931589d4e580a9d88d678f0657ca7e57c09947e43e28a20df5c052a951a431609a9596a0b0aa1c7767822a9b5998a135e6a3963a6892a1a44d485605808a3108121c901e
          else
            if b < 7 then
              if c < 1 then
                0x486786a18014a76682422392a39c6d3a2781f3aa1196a42d9781058a2a39581c0023943c844421a291a0c313a2981a5cd1029a644b29e1c90d160856621c2534682dc7a686a6c632575b61225589e3504957e42037d73c246911ea8399e64629e84a8265090a891358930c9574d7
              else
                if c < 2 then
                  0x1da1b2d62a58a601b1d05487d45d54061a1a2169e19b052a225e99a1018616a4c3dc60f98c16549129d8ce98441e5ea91e21259678c6c405e2a012855306570a7493017d2791a4025e7dc21e1a00d629f46a96129191e9a625c75135d0920062983173975400993e36cb61500b71e
                else
                  0x34c171658f265aa268d988a8e5896dd6e5a155d49498251909427630a375041440c64e4ea519767107662163a6196859f58f1c22a00928944628e16c56a810d0aa0a46c014621579219a0038823d039aa9d10ba800667c82551c994f6c711100c7cc7c25cf22869071c1dd0c6050
            else
              if b < 8 then
                if c < 1 then
                  0x276465053921c77d01175534107ea2450a70cf6553aa6058a140e6518aa7cc2562e00898db11785080e44b44980c3c6a0c9db74f6a77e02016e276981f8112db4aa3091e16c35a4095554a2608539158f9d514a5a944c45d9a21110d135880e58835b39d588598114a29a0668d40d
                else
                  0x1f44f099301a567a045c9a2563564461427a9d1d05034d33db1116a32267a199784b1065521c128d02439580186a7d4a577ce550847a2435e50e7d469c99a7552a910521151c14d4d6019a5d400017a039037a07940a60a774ca59221909a9ba5c3a39e0525365a0f3468e94224db
              else
                0x164a3d915b8638069cb0ea19722994d2dc04670865b8d124190f5018933c625660362a4687693a25825e456749539c56314111915c8df5cf74b98601c1a125490ea4489716a7e73668159547263d56dfa943df8201a485c40c95180459f1c6445a690537d5761958705510614852
    else
      if a < 11 then
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x4d52cd3e05874da7079a04d64e6a0509054e6c79014de71a4d47980e476369a29e45c84e1d086a9e24199c034404684c6db11296a4dc8c44123084e370688321a5424d470c95b04a4679802147867d015d19e75284d145a917264e851b1aa14936359780d4aa6608c63249d7227
                  else
                    0x12864cf58255c6d5a8b40b010a1f40f98829d6463db3955692099074232a09517836928a58953d67941109264921606848c055c5477498053e55437835d55c00867444088240cb89502149d6dd8824584058a634a3654124c97d83c66e58921608ea4003863235421ce5a034f509
                else
                  if c < 3 then
                    0xe05d69920271a3cc02800f49a8182824e75463d01154a57920915608db69c6da11276442372005d9545620e368c62881d9a98a2309a9352a2d4023495a8fa0752619f4809e58a439261d5dc0970d3898a5c1033823a161c90d7576d89520ca1a06ca05144d11598b5ce24e65d847
                  else
                    0x140a92e84a9a5c8144404e6a5c85984e8d28a480605342385171f9211c88284c23db7a79680a83e37cf24d6208084cf40178905e7179599141c40055676cb2882d71e14a400c91a54260954076605e68e0670c2994a471626e025d4db78865d32494f6c8a9a0844c905c02925f117
              else
                if c < 6 then
                  if c < 5 then
                    0x1876788d9c37565c730c86089672a9d69170934285e66d47210269a8001a840d48aa5551628a1510349a0369f1cb0e91d42919a51571684e569e4597e696290fa162899803e65a39d72200ea2048949420ce39956314839420c0124cb46950506050325686a5567097e84814d2062
                  else
                    0x210123853db51905a7690627c76155de2863dd9513221c38903c31527641882a03848e7a572594953913cd2696570086587e04579456d54957c60a400109c4804de8a00ca62a7281623409160cc95c225a9e718a121d81128a98e9a9e65d200128058592818a4b566a821c9a1a906
                else
                  if c < 7 then
                    0x1f0de25c6ca5ea4da92408604a6c29869e66198cda274625da1e491631e8c8594a6128691d9e71aa3671d870b7c40126a984d5272a539b8437e9307482a044633d73543943885a16c814f1571d549b51d1141875944e46d03a37a98cf5ca89794629d72554c9c17da64711e9c5708
                  else
                    0xb52511179d24c65c39d05838e20c6e88920cc094a6a65a20a4159461e48543d79647cb4a1a1c1d52046979042878430e40872583122c08407607a89063432e011910e8c7285728617a5d4db94d88101732645a44934649a44830f4204166290c555a28d14a72a92a25095e6e4506
            else
              if c < 3 then
                if c < 1 then
                  0x1a6006a79d2c398e5254de6539051da3aa1e551a4a4892a1855f64e0e3758a592665888e709a9a48a13954072854c029c3a66c418c49469269c4a04e36244ce3e81820df8209cd9cb4831c60064ea6ce6846d97936411093c422635a4db4cb6d9292666140457424082a14103815
                else
                  if c < 2 then
                    0x1b850a8e8d06c2a1d06280688f80f7a360e85c0935407de61d18e5884a35183464957088607d3065a974de7c07940e9a667d86a11272a814a5812164e62a582011f2256a40444e644a9a64123665e22ea90f3411e8856923a1389a09a01b01379a4184a8a1815700b90211685c20f
                  else
                    0x1f1c310591621f95d99366108e24e64628395ba142647913476db7d701d70f82079ba252c3482022a1f9e23dd61700762172501176885d04e62a20b0923df72180838a5582c49d331f6532d70089567ce1942a761890894a660716a066550872d61538e1486382824a5fa53a805a5
              else
                if c < 5 then
                  if c < 4 then
                    0x157927c69099d97105e20cf50338ca0d5cf9ce808a4d4458623a62a825454a0595696018e31060c00aa79f71271604f2ea58074855b02609ea43484a1e69024918c68b706a946a585d6483d1a4e193091a6972aa1739c1046959244267403e5728955516227987a5405716024d5d5
                  else
                    0x205e80190595554c2a691ce14f01b0cc9e20959694595810e644f9aa6cea8a6839904cc8a42c4a151ea90298679b1e96d291494a18f06051d72a16105b2526e842660494718741f1662a06c012806141c24291c20f9a93dc92768385014611a7a76e671d04096432a8864a680d159
                else
                  if c < 6 then
                    0x1d78281c32735b91b10b8dc28c14b98e7186865e829962401568048c10f04b09129225f28508b2e436370aaa944834c9007672252db4cf12026a55530e3454cb04a4d12193910df89244d25674799f2019c03dfa8239804ba1f5de19758584949a4280e0a6319910772a9699647e9
                  else
                    0xb09f9039c86612181c86270d10604c780e35860509f0284c120aa9789976914526440581f7de36455594b21626760e82828c380164a2398e060aa03c138fa43aa79c61c03446820a95cf2137162053e71243d01139c64827a3a5c4c56221c748744c46991f090a12680a0c2c9222
          else
            if b < 3 then
              if c < 3 then
                if c < 1 then
                  0x1c4c354091c009a180ca3a13c2aa725a2630e244d50c76a2d9a4e24321444742055b48b00590f456601900462a4330fa511d9611585a9574a2e07cc1ce60f3880c33e805e9672147e812015b68b0e18d4727a5d1403827526db0d840998339662399e11f15080064951a0649e83d5
                else
                  if c < 2 then
                    0x19813683549a173007ea7836406a44c364e3264533059db3a94632477024d04e458a855a80a154873da94031271599d9cba1c95b78d34d95b21425c7c70153843da1409006679ce26255a40ea456d591b2624630815550044225c46d924295e6995a588925a34310b44680a213386
                  else
                    0x1354495e7e61259d49d54684a05d23c41a808284d40a6e07409dd1c8a539ea9022cc15c5468566672de3498188816de8e40a460e1aa0d105ca596a028789478c5464608075137d65142d17111ea6de1e201458968d2609665c975078b0244005996156dd69b99b3874823099002e5
              else
                if c < 4 then
                  0x2a8de60588ca6681f52a55d62a6a821705346049c72496512314824060b05446061b9d361aaa060a6c39d639604011ba5a9c785b1a43d67537d7a64343a034c98144c01405481d6802a6194d5a304f7d514e00d2ce30526415086734d0e71189e534818a62132606761821b3cf1a2
                else
                  if c < 5 then
                    0x1c38590b9dd0ca54655e81221652265264b92521240139c5e695598f1d89517285a49cd44ea83952aa78616dd14105a59fa611d56941679cda6275a2693d68601d47ca2055cb0c4480a181922a88521e02a83c00288d976150936659d2861e409b3dd7980e309e49784d8544dd720
                  else
                    0x268976072c375c4e69540d76819c3aa214c9243d62473c350c20ba8b62325b6cc2829d50677590615869c418c94071152665578032014054148070105468e5dd08814f1e684215f1a152001d8a46dc2295c43d49d19003964572622d574b6aa00318288f5873e55090d176944771d
            else
              if c < 2 then
                if c < 1 then
                  0x262e704d3012e6a969974d93e708b1db74a826722a400a200b88e0161df54e40a619381509a8c0c9018a4b6549c05d306a092a9f1cf9d49c40df50a80d1c50c49040179cf40d2659838c71e72611483aa9492d3a053c344b40c9e99e8a5965d6888daa1e7a44e42205ea6817538a8
                else
                  0xa4243c50044d00d838d3576433c87a105e9c989178b7ce1d25e18cd99a8169cb4c81443df36768320f2db88e01d9df74c3c56dc74f52730d0d715988e9019a8490a8364f0171c6a027171c41dfa4444f1589c622205e9e298462a26791e06616a01f3e74a09cdaa430a64d443295
              else
                if c < 3 then
                  0x49081551b34865960758661d02a69f1545e13c14506db0c7328a9b6615507a78cf9698a43834045a3a613458428ea58e0c83c979f80e24d4673694d7610307400a8f7230d73685507c315f45531176841914a6d36c535aa9485191f50e96678d29418832655c8114c150771785b
                else
                  if c < 4 then
                    0x65db9808de5182e43910d18644dd25d49458c76175f8e54d661d4c92936d54a68d148d8a7a1a5092e68477067150d95cd22995729e68f2e40db64e91039d721a486e58121603461167846180a5916085662a9f96619da234881032e17d444940e64278669d2e969e9985993969cb
                  else
                    0xd8203600043e769a8555436dc1e92c564da0971496634d4053435a44a28636149e61e45849221138c1aa93a468ba8d4aa1df1105007811ce5033531540a33a144055f2092182879860c940daa921d11d8c31c621fa9049559e8c50a088ca5d88e64814e0218c2a4729d863790597
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0x220105603e67cf28c0c37a359b621a687801830d40876e35a56a98a60a40066271865cf4c07802967a21e311a36280c1aa64b51152a09600a7c74225dd90a0ca18a45914f58d8698cc78f2d70c46c3a2174b11e0aa3002072087684cb05d21441c8146c94134165c555c41b01fa4d
                else
                  0x189820469da458a4a41a814a674404c93c89499c88c58290a6a4e2453a005d6069802102234df49a167a5c18c49d5929d094a7c88166805873002dc25c48e74568e9c449e9e2816215a5595e49860e50d5aa0d831454e5526807e199f068aa32924e124d361a1298a9836d6a89423
              else
                if c < 3 then
                  0x1159f11c6d538684baaa2a279c31610800a28784186074a3d21e39a328e84a68f0006108478cc28699c200a976c75269461006d524d6cd50e24e0c00da08e80559c55081871b1cb34170e56a29729720864532292014a0920a65663d760d21d89075b74975d7e40264cc1c49ea2e6
                else
                  0x1f0d5992a1920809d89e2e7568a6a81e00d6ce3662599c32e1a594483615029803c57988202051854c51a21853805e065b8009120570db56a6111e63137067e42265029aa7d56a40478d9a4688635d18d81f0db31e44b08829b14d00d49e6684d196375c409a9a9973e03a63e7069
            else
              if c < 1 then
                0x21077106873185649c98836549e845e8508e039248358aa826c365509744e0e50409a41d00a11cb8653c328958f8e91961e54045168a588d5c87ce5d62176663955979e19cf18174e18810c3a55466886d9a638620087044dc6db89d5a48e118570841759185f20080a7657179c1
              else
                if c < 2 then
                  0xda292a54907d61942e7902620440654a8b76109ea853aa5010de5d76a57855d99905e685d76854e957a543a344169a01c4649e791864359335655c51e6a09e096228f2591a728059549032a6cb3941d470308c8890823d054f9e4380aaa3dd68258d11228f3801005cf3406ca424
                else
                  0x245e7940a956a63d058a2011a21cf20e3290a550440879672a61e4233995e341e7aa74520269d60835a98e84d4c05a28926279c441620f18161498b3411486203a255722265469f9012d732940022580b80a6c675f8de19c0d3a98a8708a810a0908d7de2c351878a0992c349650d
          else
            if b < 7 then
              if c < 1 then
                0x342469874b0992e758e11761b7123e00db25c9d7656661902a5731259e0c41a17e3647400118a839dda0a222726a8ea0c20e2c09263505d420f0445e9984383918a56668a9c7231a07000ea55218f0a691c41b4942d002009798e38096674c9ca1076169187c2aa81871915df061
              else
                0x166e598e7270c46823a921da526637d84c17982884461d48a9295390313525a5071578581815a69350e2c07ca45ea5b98a391a0f04a2ea4ca4194437478596269665827aa7e2a8351055e69e00230080a8a2a8d58e75310704f55c3a44290d878ba0b71d69d7934436a805d016620
            else
              0x7223a2a44da8d3064158e63d984c14291894c1e0a1780099a34482758d10c3c36844d84de8e87471dd7cb1dfa801c77151d725f21508c81a7034d07144d15a850f7c55dd20519f44fa5d2603021c978455f51e3143a111a2dd3484e645624b61972300d91369762321110532364e
      else
        if a < 12 then
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x72da559a04921a412c66a07d106591251e5d6a0896a0c17a49c34a75c80a986976556409938a4092ce1175636912a905851150055854c45b9210028919a03e23d432360c8838652118c27dc7437a285ea837db6a33a6615a407c8183825a851cf48535a0aa25929311611c365a8e
                else
                  if c < 2 then
                    0x2008a84d3144a158906228762094e09a8c025e1849016854daa036231904a955f74e2a744c00d20945c9826e419094f61fa4f45e682a1916305f7082181151012c051e12879b7a278d5098e15d40c930f90200341969a858a9b0cea2911130051978400924849f485223410a50558
                  else
                    0x6908a1d5575e865b59c3253443c42db18e1867050038cf8c521f3980c54827678806a09db4826de96110d09d816a9b5920cd5991df6292204969c74c744f7627a34d26e638055f8d99e15da66581a014212205a9a8065aa699a586463a16dda1534e84e6592a65d564a6a4196817
              else
                if c < 5 then
                  if c < 4 then
                    0x150071056a5c42038853a50212c2817709a9d20205b38f60040d5833c8a0f8e699294e6529c66871952cf8d2315927a0ea9c24a7e4aa72234cd31c81e0d91e005342795d2275d56d85125a369770591e3aa41018e3588a61820dc9a002346445e34490e4110629482e86a318e298
                  else
                    0x95994fa1aa4ba9d46a86a5dd3546284d97011db84c566a562670c184e418407a8f81b0e08c3a804144c458b1175939c955c355024a245a73db5e50c87dc8d8a1f2027238e22de60130c1989933989c35c985e20340919615640a7dd09f7178099e294da9a1a950b3a235260a225
                else
                  if c < 6 then
                    0x2361b30f21f78989f39608a0e50592a525b68860c8188011da01954b9dd3a794e9e259476048114d0e6260865a2531491c9851d46914c9329a8ba489425d24d232325328031490181c3c92e47237465df017a1864c88696926a15a092169a6479e09c52689191d49934e903a2084b
                  else
                    0xe1a979d7455c379408e2dd6d10df1815623852d60513aa1dd6c86856e55e525ca9c90889976008f84425155c5c97e421f16a90e6cd18345041e5a0a84a5959a998a96a4c65c8d58d0482a4d1d62034134da3827d59e1418a0816482a5465dd79e04a9131220697e561a9952aa714
            else
              if b < 2 then
                if c < 3 then
                  if c < 1 then
                    0x71c696a8a579c4cb6875d899984c1de8e48e708215d6237428e6a1e45294f5811165cc4cf602964a6a4e03401298d29d84c422382564ca120c03a66a975d7606181103857e95a532811e6544c5a920d144f30c0a40027e231792a60141655a0c97596da18b8572a308e7e4285740
                  else
                    if c < 2 then
                      0x234638068510c6366523995162a1661e66a34e5583636454410c2a2a0e8aa4000587a2484389068591b50da6371280f787aa08819078905d29d16d34601e18589024697249dc44c24b5a040d0191a23c026aa294e5112a0d291a04422a5720f55e70a3c994234062370929238d9a3
                    else
                      0x1585d4036988a89d74502133c578b1633dda057e180ba2a066511a901168a2640897898a149850239c74e628784c744a5d0623181941556c116445b59e54c617159423889a1c46591a0c19df0e085421686088744a865a9f4880504094635580cca970680460cc9aa0d370c952a0f
                else
                  if c < 4 then
                    0x92d112664e5474898c951930874d986667a4f6cb0606c44045da59249962379f01960966a50d8a555979e7068a63a485008c10c62081646084faa58119580525c94055961815876a6a6815854508391389519728ca021574d6aa280e88045c5424a12d57531ce78c44d90679d75e
                  else
                    if c < 5 then
                      0x2a41729e9625164cc0d996a5db15126a216526a416e74ce21e4d08d781d14d5071d940b54f6684053c041e71a95d21a6ce6e92e968c0989198ea19898e02aa2222079755a09334e968a463a66c52c50d875a34e65d6cd88e0651948ca09370700c58649374899296a60b21b5d2768
                    else
                      0x182a74680a5281a9670779e8830061d99ca48891c782a97a1368a4992980e42a87561ca51274824a0ce98d120aa18de14a6cf6d10c864b0486cd0d369f1ce650a5a9491e18527e36cf0a16225647972c32a88895c89cfa0c54f4e8a009828d011045f2e37ce20a35a7c3482505407
              else
                if c < 2 then
                  if c < 1 then
                    0xe20355a2c995f4552ea24162820f34c805a4964ea0311375f12532979788534980361a5da3663e429044f05a120602658352a9520c95c5625e878350f7e038b61d15b6135180d61dc65a40a1127e430156705294b89315f883250a653d8a16a0b1064df3a555d6c380374079a182
                  else
                    0x272d14db82995a6c20d05d064d85f79ca1268319a90da1d42532739a4a880ca278cd8ce34e45f1d75690585891564e85c7897063662a629c89d29587c0a4d89905b5105547d34e79d37cc6a55e58842563048958c364c14811c6a9a53218a470c9626592a5c20950d28d38f4684e1
                else
                  if c < 3 then
                    0x89a1547343a4e8645e34139955dc0887423072907d95401d45c750d9dc1ca2852231cc2aa61d98a29e19679d2194e13273e82648dd4a605435460d4cb6968000154dc1993e33037188a232256704c78d4a54e329e0d82542442074431c460e3628d88cf8e785e44d947358a2502a
                  else
                    if c < 4 then
                      0x23749857a8898915158971e2588240d37d07845058916a016369f38474f41e3049065e35d31d27e658e1603dc9c7184a4129a8c59d56ce1d67848929c195b0431c95a262438f9df4ea05c6e52d31015567123a38cb8949e6aa30e69a200230c81515501418501c6ca4a53ca55c483
                    else
                      0x2160c04b2df4c3a4b4880dd3e5a995d910b428aa1a1b545317a8b964a4954581e26158381b31d6529174a10caa4d56a32a9640a27673107848a041f5961199c082704920e78230144d7902467051161c030c3162ca4d5844a232d35683e521d51c2da4e9a4c5519966908ca719491
          else
            if b < 5 then
              if b < 4 then
                if c < 2 then
                  if c < 1 then
                    0x1584d0541e54a716815318b8e120669b89e7618036408646cc98e89951d0446d84011cb40950f8de4198e111885260988108152621f64105d3d2aa712618824c12899e0e019e2551437c164e88c28119c9e438c9c1a562e55a93435cc0c45447d340e3cc99f6d96661c035d1d86d6
                  else
                    0x1570224761914859f3a3a2a90355419676345424128f2ea7189515ca7548d3796508a681aa5180d74caa4474b30a6479239643e9a8219c5170e24c5658687aaa9a2547083881a8f7cd55f19270c1210c58e17a4a464d07c47e2658a624c5405a5f3949697942da7e281c51c5e51ea
                else
                  if c < 3 then
                    0xe9044d441c2181858aa2023a849001e6574820462e61c581a78c0d335d9250c324958212241204461b3524a69e87240c845b5d33548953a922046a2405a72dd8d9a0c2db5064d8500321a6358939a5c32065d318690125a3573022dc05e4620e552214448d455566090a51284497
                  else
                    0x2808a869ea2441977cc32091d0083a286a1e15c152039b740802801994a0d9e54cc91e8a46053c979209e10b9c184c2479462cb1c86ce26141f30e6e18a984850a448a118c06c068b35270f11f54e65f4d73439276222d489f9dc41a02851404d2d9027a1a8d44521222674cb15b
              else
                if c < 1 then
                  0x4a920a1415002a0620c40a42880022a65c7a15d748e8da2df0c73139cca1b7844a658054d88f1d45808a82015e64d99580cca817148e271e88e18b440540a0c7819867d59991078670267981df4c019442818689e4967224005659234944690c68c111435f7117490d741525b7ce
                else
                  if c < 2 then
                    0x1f9645212c888b5145560a2099a52003a8f90f3a59e3a022053a300a9dc1630515831872920054ca4ea5560cba8681450b2ea2c83c73e034908c6d6862a5e84b4d315c22a4ea45b8a35d38c42c549634f78071e5199c419d4212dc71e3dd10309261b2c63877da2a568758682454d
                  else
                    0x245de8d40c034332022a4db7147130171d498594d36389765fa675101d3086711a1e38b08d699011228452a4b71d7630d17dc782213a944e43e335789c8a05a828aa8b9d575c22505b56894b30f51455d3122833682583197418574dc109a670513161dd61429358e51f65d198245
            else
              if b < 6 then
                if c < 1 then
                  0x1276a4e88e55455a30158df3480130c2301a973020d734260174486591a6091a40c73a840b05b3aa2094576d15955912e050944e01e39846909a2134c87c79e14139d43c061a195a0a11eaa800e5858a61a180d7105568aa1829dc5aa8db40e94e0646217220c87c63e4687511984
                else
                  0x1d4021a052384c75b50065b5179482513dc90080ea9b4941d845a1023e09e948a763a9b8a23473c011e06320c4c34499184563df44250e0658a761299435c7082683805e59616271926c6144201a265e02835145a98c254224c74080d6a50884e45d66ce74f1115a812a3955da723
              else
                0x128ca3a559a0c251912a9925e89d95e404159aa8b8d60533082880a96968da04385890b11515805d7cd08745f38e0a69055cf8035aa3095d07551c576919f8111a136350b41e8c651005341a25f6c2515884aa938a84251c7d61c41690df2941405a71005dc24d89b30d94821f000
        else
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x940350c3ca4a9867a6860f89f018a495d13c051529790a70f29e9c25601098cf160804aa306834a58120f6ea3d8983a4e54149662851b0d344771d41925fa062c324624131748a16a1c129d2116e260264505d70510ea5c81a98ba5d3a05030552a236651d21ea574693146cd984
                else
                  if c < 2 then
                    0x7c8663a2678d6e35e121654c91071a869a405a89633811994143ca60400f1d23979937e518855f59e2286911a82562031de2a67d29c92450196e34a370e7099d815380599845f0518991a661d95588144d1e144f59300069f91420572774039550159b0c871255942245b34c883
                  else
                    0x122e019f8407e48a84d73043c6a13a22962892081aa761529b59864444f22830c7c72a56042046a42d88687101128887246a92e109d25635a799a5515f7162209039873840281a4a9720165226449194d1c574c6a26d258c8d52de7804e46aaa281e54d09dc71442a7889a844384d
              else
                if c < 4 then
                  0x888d2144233991211c382a9de05ca8150801aa035674028d79de5613246975e740f9150ca95d5e078746a21b41202074c7547aa04e7c57dc14e1c02a39d711194b78459839784f0886e18994289604c12450c11588871071422612d22265e114ba0448e3dc2952a25025d354e35f
                else
                  if c < 5 then
                    0x2400340b98152144a86381398d3205107ea8192664a56807e899528a5135526462a125499969f8ce2928df11679944e70c40a149a2598f08689400d4141a60550e522165d4d060254d9c629aa612a81598ce0a350e4823915436d00a51480671cb2171e3301a4522122095d960482
                  else
                    0x97d685731989b1a695ea4c784729226314a8189045f39444070d3ce7519988c441c9c77228030483a40961276e302920588aa5aa883db35834011e56044130c2e59675d23cea65a2045e14d3d281d5ca1a98275c875e11199f8a25097941997028dc7998096860c5aaa7240d868c
            else
              if b < 2 then
                if c < 2 then
                  if c < 1 then
                    0x243472416df26aa409e71678da08e8c469901a0614c44a018138420f5de61738d04b8c072355e24875b7a474622aa1d40a96665560d70698c56736a90da4806770a08ea8b3df3007d29205a50689e08aa15796a7097cc72991705759d0975244de20a0524de340a808c81a890315e
                  else
                    0x130948946c551f85f14a81d39b22514c2d80527574deaa90506908c38dd9620dc8021978013844c95d55564a80421a62024956802400286198903a51988a774998e00f0c125501149814340c1410c48db71c69881f69c7e131274c6c488681a4a900914530f7184049451e85690ea
                else
                  if c < 3 then
                    0x247d10635d968b65b0c69e03988499dc5d005b2d205c76525c0e924a712a1f6625560d828b3e755455554d79f3127c40695cd20e3808e47471c440582861561d9c998d54386561da518ea24f99302176000014d29d416929425a55396a47a8d9286dc9610de79f59c36615e216a88
                  else
                    if c < 4 then
                      0x1764a6c154660e69d2c51265d40c90e59440151124cf49458a0028480058262dd82342675a49e3d14c291a6c142328e2550c769601b047896380a578005050a489ea8b4215ca6039c05c10de3dd71e99d4aa4c58ca4497e079f8d2aa57619de8110513633586a300c164788a81727
                    else
                      0xc7181e394f3a27030598a42e57643125d12808225d830149e882443093243a001cf3dd4cd4c60129664541aa8a99e74c62e981854d1c918d7e89cd40d98e62a15618d42614b95f06711e7d29585dd9e99d66c97010c349c8203298278d765b51c21835f9901a1784485a562627cc
              else
                if c < 2 then
                  if c < 1 then
                    0xd58441465569f2c924c9565928e71128633607191496d61e98cd0d96db461980aa384b3d634f0e31831c944a7061236db069a8e7e482131415261882179ea6a7876212871e838008005e7232440c772406a09a6d38473923a81aa4858209cc4a7068482101a0e5e56516425d360c
                  else
                    0x1b8c70c509431c6e74c975b89861a35b40611b2e71076a994509415904e86191a32196a8127c199674e2d85ca3c58110e624211a644a438627d13a58158df8143d64a502254e91146501739f12595e5a322144a6130d401779f4683e5a0799004229215531c40764e7453a778f403
                else
                  if c < 3 then
                    0xc8a35422161888a668da0b69da8a5d55865d386085e30b3874676e88e695155b517a0f51ca4d7149cc708181665569a2a4558c56400007cf34b30f0e321e5169951214dc1623943465d632a6866c985320e819069a8b0d375a9e6a617d454a0638247103a248f7a4382a2524a9d7
                  else
                    0x1704a36772221642268c51528d34e7665d45da2cd1605231980e67e742354e6094610d718c5cd325a8904b29438924d84674110439545265831224a05b5ca8e089319830504738709d5e65678a07c76970c764d51504745d1272dc7931627c48895a13468e7515a487828985a090c
          else
            if b < 4 then
              if c < 1 then
                0x2171e4219cf0155107a63da5c971b554828a231030419060636685a63a041011615c24c48122344651028e48e41d4e82467498c47854569cd85c5017e164f5595550db40c5225407cba030aa2ca4c79c525fa923642204518d35152264242250e5a00a4b2a475f961723049126866
              else
                if c < 2 then
                  0xf91f49224d0296c230a5641615857e739a91b91b7a78c379680faaa9258cb1e869e64e32065d99d9c38495e518a0091440200183da91d5d26a914a3e38c896280f51e4942969d9a0c9459a18e9a910131821c245f7cb61001d520a931d09e45c01dc5c72475dc15110a611509354
                else
                  0x1624500c4a10a648a58134b45031474812151145b3d09c82534d914d96075211068649e0e20537d49127532664484816154819584cf4ea5a32a3a691854de50c7102a205c0e409b7925453df15672374f692a5d59a4c27dc9613440693016487965619814699ca6960570da311561
            else
              if b < 5 then
                if c < 1 then
                  0x2170b48145990811e121a2aa9e35298c5c18a759488d10d11d8120632cc0c488479555382144b1447142014c72ea5a04059d651f2d801b1584563db80f05915c4c9a531da3015a19009a87839db01e54c423a8a91b70a08c6ea6850a87d31e940c6402196cf6e501334f2855c75e0
                else
                  0x1d7cd3d888a9127d56e93e12471626d51491424d62d00625619917c01d775814531f4c86ca3625815da70ba8a7d039e4504615d17616a259f9d75537c108750e34235b116804459406107aa98c07583df9cb5811479160c189b05f4641c55213038c49e91888de55e6e4989a0c3e2
              else
                0x4288822554de3dc21d7847684665a12633a77284e69a579f0a76d35575410132e689a0c9215566207aa39251c134f9527c51cb2200c74e500c1800068555296e14246d42a55983cc50b34c6dca910112891191cd3d40226493e83aa6947cc92774530909b1546171cc3e8786588
  else
    if a < 15 then
      if a < 14 then
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x156c76aa22a2247814a36452c5a507134435425079133247ca24935281f2150951c32cf5a68134e885f39089ea2a0696063124473c962a35b825056a204c22c04e79cb55834b14428d39d7503895d29ea1cf150716a0641e04f54c2431181e0a897839886a59848ca56234618674e
              else
                0xa68a4a19cd6081434c17289d5853a832ce5d5a9a0446d80910073c63a494c19e00341a50384b20914171849e9415003e46656867223496e860185860958191b0267c488c21e1c70aa65316026914629b31d85f09f3c494ca94a1d48b5521446952e8415947325769a659ccaa0702
            else
              if c < 3 then
                0x121a2a140d28d2251a0586a18385d4d26027c59944e70984cb90745946389d81c68c9dc45404a12a5294d030540251b12561324e1cc45d2190272e948500161a295a9a8579a268a3de90455679394101f9e669539166206965181c91b2c88438864e38475a88132a31542a2146518
              else
                if c < 4 then
                  0x894ea42563414a1c8907451537897434684946d43df26691650e45b2e231435d607268663a111561c70472de61974600fa8c45b3d575f4221df9a77cd0544453894a018480d81da9f60a0a35673920a82d544c6221161289a452815449f3282430202117a279b6598a0a0a5c2980
                else
                  0x34896650449c33e4a5c79ca579a58612e041a36829f9e58e788e2242912e974670b4c51de25c70005c71c71105c75890179962a089791544269a836e50562c181b45295a5560a14c156655e5584897205c09689a674d30856a65a10e318a4a7296644e016451421f3e704a44f98d
          else
            if c < 2 then
              if c < 1 then
                0x455d9de9ce3031489449153470df3c964b68c8939e375ca197c57421e932229711d8870a92821d822816141b56354185d0c254f14575074ea1871462281c10a6111a761b0272e869e4a4a1815c202329509a884a00a42607ce2e729d4c80032a96a40054e504e1414565288a4047
              else
                0x1504f591a8538da5f54978700c8983e999f8dd4e71e32c976225e2c628d3172538994449d50e20a46518288a758360895338286515b34378b25120a70d2a68a248d4d43a05278ca9da70a58f34710c1674a221555f4c34e091d7079464812673590e99669880630c40d158798998a
            else
              if c < 3 then
                0x1c95e71b3833249646e44dc7568648e900224656a811244a11a8d3a808c3218993da096762a12a45a2aa1534332a4df5cb51a50c31899585274630a8222230d01082df9dd3079a320b26a89e7834295231c49c83477921491579a7a6a922681a0442a4860e68c8a422000d73cd2e7
              else
                0xd92891210f04854b9d18298e565d5e49e70183071a37284639601a879f980a8725968240e5564e82d20d620a6822961c4a0a38f92074214570c4899164420cc7551476892809627510270cd4521c31651128e42264dd82311235d20b423a1109f49b1552864d761b1258019ca510
        else
          if b < 3 then
            if c < 1 then
              0x1e9618923976218cca932d86db5c61a82272e605c4a951d06336554462146a0da52689278b2dc3a24184db18710ba500db3110ca996a5002259e94ea0d46539250f04c5ddaa56843430cf787a845c252716a767643aa11e1a403091cf9a191aa9c1655493832c99070c18e938e99b
            else
              if c < 2 then
                0xe6e83e9682668a4f0934849e269d69d183942a1888e7e18c04882d004c400811105a0249f8e278151091838f41022a1278c12e86610e019498d3e9647557666a8c09e70851248200f4a2a1b2df69f914a2795d61072564105890c819560563a641ca25909ea8f6483cd885a0c428
              else
                0x98d32cea926db40585f60a7a409a2d30a54cd7e69a58e031974725e65712a2e84a139a5634574480e98269813a905d9dd7c780d71d0646499e750c4422d384f2c20d67a956730c0d62573066a74ea2ce0ddaa01500d67927857d985a6cd0c388238c21b511324903109405842987
          else
            if b < 4 then
              if c < 1 then
                0x69d52df8e55e90124887978238d78000888c62838098c04406072568c112a5193d48020222027901d41e2280500a4481c08a34c92069b9e6085624aa51909618272189dd15a765aa47e9a6914e22aa8545025b95a857a55a5456318e79f1d73ce3e799658895f84f2d74260dc8e4
              else
                0x330d9c205c50685284819e2575991e261e7632d41192db5c64442a2067a296cf8a50260574a646190e0a9a415c09699159e00e22683950a05537c7a1c4e12516024d91c88152973e01625830d562026510f5cf81caa691001c4033096a4a4f5132298e58685c2a1102868c2cf2a8
            else
              0x219654ca9e880630395071344c91314f0540051c47de7e2a9794b642095899aa44011868860e12a6a061c409b8c789e5a572598a5186016426686506d8a190da5db0e67d849e4cc7507621aaa058a16c24a609e6205df6e72e292576a78e30345d04c7e5064824a1778838f81d745
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x428849e4893e47e75666e3265a0e52a21726971531e2145c404859f6629e79d71c310f1802e58c894334b3d016165d7df09762576a55d5d314f9960a89de60e3293cc68b85081524d95d72851f1614423249c16d332405a8977ea1df9c722660900768e100414a9068889a5594e5
              else
                0x1c4a32907e078d9e366850b50905045c95759061d8c63d63e12006650842666d61681d48a394c2433056995486089de54d6a48cf81a5142061e08c83143819293e634529fa112cb6a33c99a270085ba90a07a544a461135f05059e7e864514a6c76d27e57044684836a846a6d1015
            else
              if c < 3 then
                0x33de0515044d468542111054c08b91e9d90cf3c10e21c925c6cb68278c6509273a26ea7531640984565c315352238485348380b0e474da59a46016809147a9a4cf78640300591782251689d10e0280cfa5431589e0d58894535d762370296231e2167614245cd52592a19d2d44c4
              else
                0x1a35845f3458e701a51ea1031775f463a636a2a8c58f01b0e25c602679538109f88c6468e85c501579505ea8721694971c69e2683896098aa3d01aa1c21a82d135d7e45d05c19987c872779828d85d4856a82d025689f0413261195e29d89264e2a658802902ce8ce61f819089543
          else
            if c < 1 then
              0xd2db424aa19873dc55a78e24994fa289a599e7e566391911f09021e5096c59831a55d6a5a347a144dfa681a951415c443593aa27681577588a18db5ea2c670945d54648819f40f4169e310c12375020a1cf2663802277910c1096667a0d7d34c31c164939a2e049114d7a1042196
            else
              if c < 2 then
                0x255201034a040f04b9064dc8de6013c522838b81565a622498a44a694199e01a411329aa0328a9848dcaa044558160b94b4d731f7c38568a5a2531aaa29a27639596d346aa9fa6a11fa9e90440185b44040e0c522a15705e42020426471328531aaa90d211012438b4ca1c1120963
              else
                0x27557a9855350c84f4a57287969c53a508d610a6055aa2a91e0a621b4a01df7ea4ca20b51e5a54071e099c4002a53a169e38444d6901961099e15615292076e990d8142105530d518994f6d53195d89233625580101189163161e934819510d18ba5291851b411a8c7607a52aa68e
        else
          if b < 3 then
            if c < 1 then
              0xe05968e0ca3aa00d1445d399319b81b80e8c305b91d62319109d1cc3d09e07a2a9b19b18610d5e40684209a58d59cf45821c08e1848447a351b20b81e1651e78526063917031c41667dc1dd64ba816db6556a54c524548da839916e47921ea0a132405e1e01916e439658f78b202
            else
              0x84834543e6895aa43e159534ca239a42cb6de49a5ce5dd8d791449490b518a0e0e44918099e888365f3d85173de4236662a241da4c68b493a8fa0c9163e22966a49d00288d12200cb34721478d0c55d16546965a724b666090a574a240762a7cc38e6d18996c124148a64b90d997
          else
            0x745f04d88b3c395f89294f6caa0f9995648cc5993cc08514c223316522a577a2a238d83844c940434556aa0c4610d178091e0600e690f2c10999a35503dc7dc65544608448b1514a035e8505a981295d59da075180000a0551a513288267692567cf44fa2a70509400ba163c910b
    else
      if a < 16 then
        if b < 1 then
          if c < 1 then
            0x1526a95f92a05649d2db1a0780a8544b1477989d340a2d756a0a01934caa8d160803994a1c75a6c99063e17a670a6ce2d78c4923341142a83122aa11526e490960699f2131d83a25de64005e7285ea7ca18e9d8a8230c7d81562d490071496100d7203a9a6022604869724b154917
          else
            if c < 2 then
              0x124b24460b8059c40070454de96088934d30549b79d4d19477c86dd4173c61ca2610658066124d25c5a546d2a0e26565d72190d5d44d1a626125d805789059091e021543a826a665591224d75a9443655e831c3e5109aaa21a8dd0cd96819800a58b1189029d690c50a94f6d7264
            else
              0x3511174607e58db5299a795794c9dfa56a6454941848f8237c11d55627e650680d81d28c7019565857590946229c648d8c40680a595da4da2a3e90d97cf29f69c1241156025122d795c125a876e728496106679a9e38d18e879080b5105dd004a148934622012453673610261d3
        else
          if b < 2 then
            if c < 1 then
              0x2594405c4c26499d904d3d699c5d1a4f95e78940e0d23994e5a4d11240501e7488a0a46a1a9a47e92d49e294106a4dd5c809c16605a72528c59d1e42248a08a11482c222771b24f5d13612432a36293691d7a02a1a55108e7c08231c46c984841e5810124aa38f3448684802c935d
            else
              0x542801e04811f6d671a7d93011ce25c5e93885d58531d90a664a0d13e13d18141611483048151a790494f6aa10349931aa062e861c61b4c71dd127a5d11b8a66284c39cd0178294a239342001c8c048e889756224869a007c41e1a4a8861d32678cc1531c750f615240a2399665a
          else
            0xd1ea2d465e8801425cd78415856735560b28c30e1d50a078ea9e66900e3e200e30d75550a6d141680520438156128b0159aa0c4758aa1069201390819048aa840938daa74da3d05038d02640833c61c22d91112e968489f9d62e480d7c04290595425a816585fa139a48230588c7
      else
        if a < 17 then
          if b < 1 then
            if c < 1 then
              0x297221da5465da2827ce4d72dc68e954a86a273a20232676d061f2c562236038d75d5219db11da2170440279435f80299456072795b2d54cf6061a82a430d30001c482281a093e07dc7421918918c86c94804c940d1e039e494a92789496758056aa81a3a8ba4251d424087651195
            else
              0x1d291a5381d5925240d99a97277062681030116914e934ea9ea9088524d60e34c0076c32109829d049d7496095992a604d797226a83908a0d8a99295c70633152468626db8c178c04fa9715e88c91524e1a449158556528175662381141e6d31177a345b09ca9144c3c175eaa02a6
          else
            0x92661e0a921138260d65d5029a5585871845ea9342a7c8a0b0e499a8caa647cb80a20556622059499ea0f4aa5c455796841c6917d198634e40078839b0523d87de0dda1391645b1100c50e166071031670351e4a924b70aaa199a39a7401e3a247db84a8127289c301f91f90d9a9
        else
          0x1331e0c01dd24461b7de84670408ea599662d649374d8447893486239dc6939256d79424136247d675704800274a39c6091c41067d66ce0595558929c25a761d1a70a07d46e914a95e2a070d9071a32078227504a56cd71b1900553e88a344b00f25669e4571ce6a96e32d286734a

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 5120)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2560)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1280)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 640)) &&& 0xffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 320)) &&& 0xffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 160)) &&& 0xffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 80)) &&& 0xfff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff
  let x := (x ||| (x <<< 40)) &&& 0x3f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 43 46 63 1099511627775 147 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 46 :=
  certifiedLie 43 46 63 1099511627775 147 pick data valid

#print axioms TasakaFour.Packed.N046.iso
end TasakaFour.Packed.N046
