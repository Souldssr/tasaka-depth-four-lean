import FourLieCertificate

/-! Kernel-checked witness for weight 52. -/
namespace TasakaFour.Packed.N052
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 20 :=
  if i < 110 then
    if i < 55 then
      if i < 27 then
        if i < 13 then
          if i < 6 then
            if i < 3 then
              if i < 1 then
                ⟨0,1,0,19,rfl⟩
              else
                if i < 2 then
                  ⟨0,1,1,18,rfl⟩
                else
                  ⟨0,1,2,17,rfl⟩
            else
              if i < 4 then
                ⟨0,1,3,16,rfl⟩
              else
                if i < 5 then
                  ⟨0,1,4,15,rfl⟩
                else
                  ⟨0,1,5,14,rfl⟩
          else
            if i < 9 then
              if i < 7 then
                ⟨0,1,6,13,rfl⟩
              else
                if i < 8 then
                  ⟨0,1,7,12,rfl⟩
                else
                  ⟨0,1,8,11,rfl⟩
            else
              if i < 11 then
                if i < 10 then
                  ⟨0,1,9,10,rfl⟩
                else
                  ⟨0,1,10,9,rfl⟩
              else
                if i < 12 then
                  ⟨0,1,11,8,rfl⟩
                else
                  ⟨0,1,12,7,rfl⟩
        else
          if i < 20 then
            if i < 16 then
              if i < 14 then
                ⟨0,1,13,6,rfl⟩
              else
                if i < 15 then
                  ⟨0,1,14,5,rfl⟩
                else
                  ⟨0,1,15,4,rfl⟩
            else
              if i < 18 then
                if i < 17 then
                  ⟨0,1,17,2,rfl⟩
                else
                  ⟨0,2,0,18,rfl⟩
              else
                if i < 19 then
                  ⟨0,2,1,17,rfl⟩
                else
                  ⟨0,2,2,16,rfl⟩
          else
            if i < 23 then
              if i < 21 then
                ⟨0,2,3,15,rfl⟩
              else
                if i < 22 then
                  ⟨0,2,4,14,rfl⟩
                else
                  ⟨0,2,5,13,rfl⟩
            else
              if i < 25 then
                if i < 24 then
                  ⟨0,2,6,12,rfl⟩
                else
                  ⟨0,2,7,11,rfl⟩
              else
                if i < 26 then
                  ⟨0,2,8,10,rfl⟩
                else
                  ⟨0,2,9,9,rfl⟩
      else
        if i < 41 then
          if i < 34 then
            if i < 30 then
              if i < 28 then
                ⟨0,2,10,8,rfl⟩
              else
                if i < 29 then
                  ⟨0,2,11,7,rfl⟩
                else
                  ⟨0,2,12,6,rfl⟩
            else
              if i < 32 then
                if i < 31 then
                  ⟨0,2,13,5,rfl⟩
                else
                  ⟨0,2,14,4,rfl⟩
              else
                if i < 33 then
                  ⟨0,2,15,3,rfl⟩
                else
                  ⟨0,3,1,16,rfl⟩
          else
            if i < 37 then
              if i < 35 then
                ⟨0,3,2,15,rfl⟩
              else
                if i < 36 then
                  ⟨0,3,3,14,rfl⟩
                else
                  ⟨0,3,4,13,rfl⟩
            else
              if i < 39 then
                if i < 38 then
                  ⟨0,3,5,12,rfl⟩
                else
                  ⟨0,3,6,11,rfl⟩
              else
                if i < 40 then
                  ⟨0,3,7,10,rfl⟩
                else
                  ⟨0,3,8,9,rfl⟩
        else
          if i < 48 then
            if i < 44 then
              if i < 42 then
                ⟨0,3,9,8,rfl⟩
              else
                if i < 43 then
                  ⟨0,3,10,7,rfl⟩
                else
                  ⟨0,3,11,6,rfl⟩
            else
              if i < 46 then
                if i < 45 then
                  ⟨0,3,12,5,rfl⟩
                else
                  ⟨0,3,13,4,rfl⟩
              else
                if i < 47 then
                  ⟨0,3,14,3,rfl⟩
                else
                  ⟨0,4,0,16,rfl⟩
          else
            if i < 51 then
              if i < 49 then
                ⟨0,4,1,15,rfl⟩
              else
                if i < 50 then
                  ⟨0,4,2,14,rfl⟩
                else
                  ⟨0,4,3,13,rfl⟩
            else
              if i < 53 then
                if i < 52 then
                  ⟨0,4,4,12,rfl⟩
                else
                  ⟨0,4,5,11,rfl⟩
              else
                if i < 54 then
                  ⟨0,4,6,10,rfl⟩
                else
                  ⟨0,4,7,9,rfl⟩
    else
      if i < 82 then
        if i < 68 then
          if i < 61 then
            if i < 58 then
              if i < 56 then
                ⟨0,4,8,8,rfl⟩
              else
                if i < 57 then
                  ⟨0,4,9,7,rfl⟩
                else
                  ⟨0,4,10,6,rfl⟩
            else
              if i < 59 then
                ⟨0,4,11,5,rfl⟩
              else
                if i < 60 then
                  ⟨0,4,12,4,rfl⟩
                else
                  ⟨0,4,13,3,rfl⟩
          else
            if i < 64 then
              if i < 62 then
                ⟨0,4,14,2,rfl⟩
              else
                if i < 63 then
                  ⟨0,5,1,14,rfl⟩
                else
                  ⟨0,5,2,13,rfl⟩
            else
              if i < 66 then
                if i < 65 then
                  ⟨0,5,3,12,rfl⟩
                else
                  ⟨0,5,4,11,rfl⟩
              else
                if i < 67 then
                  ⟨0,5,5,10,rfl⟩
                else
                  ⟨0,5,6,9,rfl⟩
        else
          if i < 75 then
            if i < 71 then
              if i < 69 then
                ⟨0,5,7,8,rfl⟩
              else
                if i < 70 then
                  ⟨0,5,8,7,rfl⟩
                else
                  ⟨0,5,9,6,rfl⟩
            else
              if i < 73 then
                if i < 72 then
                  ⟨0,5,10,5,rfl⟩
                else
                  ⟨0,5,11,4,rfl⟩
              else
                if i < 74 then
                  ⟨0,5,12,3,rfl⟩
                else
                  ⟨0,6,1,13,rfl⟩
          else
            if i < 78 then
              if i < 76 then
                ⟨0,6,2,12,rfl⟩
              else
                if i < 77 then
                  ⟨0,6,3,11,rfl⟩
                else
                  ⟨0,6,4,10,rfl⟩
            else
              if i < 80 then
                if i < 79 then
                  ⟨0,6,5,9,rfl⟩
                else
                  ⟨0,6,6,8,rfl⟩
              else
                if i < 81 then
                  ⟨0,6,7,7,rfl⟩
                else
                  ⟨0,6,8,6,rfl⟩
      else
        if i < 96 then
          if i < 89 then
            if i < 85 then
              if i < 83 then
                ⟨0,6,9,5,rfl⟩
              else
                if i < 84 then
                  ⟨0,6,10,4,rfl⟩
                else
                  ⟨0,6,11,3,rfl⟩
            else
              if i < 87 then
                if i < 86 then
                  ⟨0,6,12,2,rfl⟩
                else
                  ⟨0,7,1,12,rfl⟩
              else
                if i < 88 then
                  ⟨0,7,2,11,rfl⟩
                else
                  ⟨0,7,3,10,rfl⟩
          else
            if i < 92 then
              if i < 90 then
                ⟨0,7,4,9,rfl⟩
              else
                if i < 91 then
                  ⟨0,7,5,8,rfl⟩
                else
                  ⟨0,7,6,7,rfl⟩
            else
              if i < 94 then
                if i < 93 then
                  ⟨0,7,7,6,rfl⟩
                else
                  ⟨0,7,8,5,rfl⟩
              else
                if i < 95 then
                  ⟨0,7,9,4,rfl⟩
                else
                  ⟨0,7,10,3,rfl⟩
        else
          if i < 103 then
            if i < 99 then
              if i < 97 then
                ⟨0,7,11,2,rfl⟩
              else
                if i < 98 then
                  ⟨0,8,2,10,rfl⟩
                else
                  ⟨0,8,3,9,rfl⟩
            else
              if i < 101 then
                if i < 100 then
                  ⟨0,8,4,8,rfl⟩
                else
                  ⟨0,8,5,7,rfl⟩
              else
                if i < 102 then
                  ⟨0,8,6,6,rfl⟩
                else
                  ⟨0,8,7,5,rfl⟩
          else
            if i < 106 then
              if i < 104 then
                ⟨0,8,8,4,rfl⟩
              else
                if i < 105 then
                  ⟨0,8,9,3,rfl⟩
                else
                  ⟨0,8,10,2,rfl⟩
            else
              if i < 108 then
                if i < 107 then
                  ⟨0,9,1,10,rfl⟩
                else
                  ⟨0,9,2,9,rfl⟩
              else
                if i < 109 then
                  ⟨0,9,3,8,rfl⟩
                else
                  ⟨0,9,4,7,rfl⟩
  else
    if i < 165 then
      if i < 137 then
        if i < 123 then
          if i < 116 then
            if i < 113 then
              if i < 111 then
                ⟨0,9,5,6,rfl⟩
              else
                if i < 112 then
                  ⟨0,9,6,5,rfl⟩
                else
                  ⟨0,9,7,4,rfl⟩
            else
              if i < 114 then
                ⟨0,9,8,3,rfl⟩
              else
                if i < 115 then
                  ⟨0,9,9,2,rfl⟩
                else
                  ⟨0,10,2,8,rfl⟩
          else
            if i < 119 then
              if i < 117 then
                ⟨0,10,3,7,rfl⟩
              else
                if i < 118 then
                  ⟨0,10,4,6,rfl⟩
                else
                  ⟨0,10,5,5,rfl⟩
            else
              if i < 121 then
                if i < 120 then
                  ⟨0,10,6,4,rfl⟩
                else
                  ⟨0,10,7,3,rfl⟩
              else
                if i < 122 then
                  ⟨0,10,9,1,rfl⟩
                else
                  ⟨0,11,2,7,rfl⟩
        else
          if i < 130 then
            if i < 126 then
              if i < 124 then
                ⟨0,11,3,6,rfl⟩
              else
                if i < 125 then
                  ⟨0,11,4,5,rfl⟩
                else
                  ⟨0,11,5,4,rfl⟩
            else
              if i < 128 then
                if i < 127 then
                  ⟨0,11,6,3,rfl⟩
                else
                  ⟨0,12,2,6,rfl⟩
              else
                if i < 129 then
                  ⟨0,12,3,5,rfl⟩
                else
                  ⟨0,12,4,4,rfl⟩
          else
            if i < 133 then
              if i < 131 then
                ⟨0,12,5,3,rfl⟩
              else
                if i < 132 then
                  ⟨0,12,6,2,rfl⟩
                else
                  ⟨0,13,3,4,rfl⟩
            else
              if i < 135 then
                if i < 134 then
                  ⟨0,13,4,3,rfl⟩
                else
                  ⟨0,13,5,2,rfl⟩
              else
                if i < 136 then
                  ⟨0,14,2,4,rfl⟩
                else
                  ⟨0,14,3,3,rfl⟩
      else
        if i < 151 then
          if i < 144 then
            if i < 140 then
              if i < 138 then
                ⟨1,3,1,15,rfl⟩
              else
                if i < 139 then
                  ⟨1,3,2,14,rfl⟩
                else
                  ⟨1,3,3,13,rfl⟩
            else
              if i < 142 then
                if i < 141 then
                  ⟨1,3,4,12,rfl⟩
                else
                  ⟨1,3,5,11,rfl⟩
              else
                if i < 143 then
                  ⟨1,3,6,10,rfl⟩
                else
                  ⟨1,3,7,9,rfl⟩
          else
            if i < 147 then
              if i < 145 then
                ⟨1,3,8,8,rfl⟩
              else
                if i < 146 then
                  ⟨1,3,9,7,rfl⟩
                else
                  ⟨1,3,10,6,rfl⟩
            else
              if i < 149 then
                if i < 148 then
                  ⟨1,3,11,5,rfl⟩
                else
                  ⟨1,3,12,4,rfl⟩
              else
                if i < 150 then
                  ⟨1,3,13,3,rfl⟩
                else
                  ⟨1,4,2,13,rfl⟩
        else
          if i < 158 then
            if i < 154 then
              if i < 152 then
                ⟨1,4,3,12,rfl⟩
              else
                if i < 153 then
                  ⟨1,4,4,11,rfl⟩
                else
                  ⟨1,4,5,10,rfl⟩
            else
              if i < 156 then
                if i < 155 then
                  ⟨1,4,6,9,rfl⟩
                else
                  ⟨1,4,7,8,rfl⟩
              else
                if i < 157 then
                  ⟨1,4,8,7,rfl⟩
                else
                  ⟨1,4,9,6,rfl⟩
          else
            if i < 161 then
              if i < 159 then
                ⟨1,4,10,5,rfl⟩
              else
                if i < 160 then
                  ⟨1,4,11,4,rfl⟩
                else
                  ⟨1,5,2,12,rfl⟩
            else
              if i < 163 then
                if i < 162 then
                  ⟨1,5,3,11,rfl⟩
                else
                  ⟨1,5,4,10,rfl⟩
              else
                if i < 164 then
                  ⟨1,5,5,9,rfl⟩
                else
                  ⟨1,5,6,8,rfl⟩
    else
      if i < 192 then
        if i < 178 then
          if i < 171 then
            if i < 168 then
              if i < 166 then
                ⟨1,5,7,7,rfl⟩
              else
                if i < 167 then
                  ⟨1,5,8,6,rfl⟩
                else
                  ⟨1,5,9,5,rfl⟩
            else
              if i < 169 then
                ⟨1,5,10,4,rfl⟩
              else
                if i < 170 then
                  ⟨1,5,11,3,rfl⟩
                else
                  ⟨1,6,2,11,rfl⟩
          else
            if i < 174 then
              if i < 172 then
                ⟨1,6,3,10,rfl⟩
              else
                if i < 173 then
                  ⟨1,6,4,9,rfl⟩
                else
                  ⟨1,6,5,8,rfl⟩
            else
              if i < 176 then
                if i < 175 then
                  ⟨1,6,6,7,rfl⟩
                else
                  ⟨1,6,7,6,rfl⟩
              else
                if i < 177 then
                  ⟨1,6,8,5,rfl⟩
                else
                  ⟨1,6,9,4,rfl⟩
        else
          if i < 185 then
            if i < 181 then
              if i < 179 then
                ⟨1,6,10,3,rfl⟩
              else
                if i < 180 then
                  ⟨1,7,3,9,rfl⟩
                else
                  ⟨1,7,4,8,rfl⟩
            else
              if i < 183 then
                if i < 182 then
                  ⟨1,7,5,7,rfl⟩
                else
                  ⟨1,7,6,6,rfl⟩
              else
                if i < 184 then
                  ⟨1,7,7,5,rfl⟩
                else
                  ⟨1,7,8,4,rfl⟩
          else
            if i < 188 then
              if i < 186 then
                ⟨1,7,9,3,rfl⟩
              else
                if i < 187 then
                  ⟨1,8,3,8,rfl⟩
                else
                  ⟨1,8,4,7,rfl⟩
            else
              if i < 190 then
                if i < 189 then
                  ⟨1,8,5,6,rfl⟩
                else
                  ⟨1,8,6,5,rfl⟩
              else
                if i < 191 then
                  ⟨1,8,7,4,rfl⟩
                else
                  ⟨1,8,8,3,rfl⟩
      else
        if i < 206 then
          if i < 199 then
            if i < 195 then
              if i < 193 then
                ⟨1,9,1,9,rfl⟩
              else
                if i < 194 then
                  ⟨1,9,3,7,rfl⟩
                else
                  ⟨1,9,4,6,rfl⟩
            else
              if i < 197 then
                if i < 196 then
                  ⟨1,9,5,5,rfl⟩
                else
                  ⟨1,9,6,4,rfl⟩
              else
                if i < 198 then
                  ⟨1,9,7,3,rfl⟩
                else
                  ⟨1,10,3,6,rfl⟩
          else
            if i < 202 then
              if i < 200 then
                ⟨1,10,4,5,rfl⟩
              else
                if i < 201 then
                  ⟨1,10,5,4,rfl⟩
                else
                  ⟨1,11,3,5,rfl⟩
            else
              if i < 204 then
                if i < 203 then
                  ⟨1,11,4,4,rfl⟩
                else
                  ⟨2,5,3,10,rfl⟩
              else
                if i < 205 then
                  ⟨2,5,4,9,rfl⟩
                else
                  ⟨2,5,5,8,rfl⟩
        else
          if i < 213 then
            if i < 209 then
              if i < 207 then
                ⟨2,5,6,7,rfl⟩
              else
                if i < 208 then
                  ⟨2,5,7,6,rfl⟩
                else
                  ⟨2,5,8,5,rfl⟩
            else
              if i < 211 then
                if i < 210 then
                  ⟨2,5,9,4,rfl⟩
                else
                  ⟨2,6,4,8,rfl⟩
              else
                if i < 212 then
                  ⟨2,6,5,7,rfl⟩
                else
                  ⟨2,6,6,6,rfl⟩
          else
            if i < 216 then
              if i < 214 then
                ⟨2,6,7,5,rfl⟩
              else
                if i < 215 then
                  ⟨2,6,8,4,rfl⟩
                else
                  ⟨2,7,4,7,rfl⟩
            else
              if i < 218 then
                if i < 217 then
                  ⟨2,7,5,6,rfl⟩
                else
                  ⟨2,7,6,5,rfl⟩
              else
                if i < 219 then
                  ⟨2,7,7,4,rfl⟩
                else
                  ⟨2,8,4,6,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 15 then
    if a < 12 then
      if a < 11 then
        0x0
      else
        if b < 5 then
          if b < 2 then
            if b < 1 then
              if c < 5 then
                if c < 2 then
                  if c < 1 then
                    0x429dfce5ee82877909eab3b0e9073f82bc630f4d031150a420a8a0daad3e8060cf01036ad909a73722398a286cb56950c896fa3a79b6c0002012ac896ee3b3052211d7d120de72151860f66a0c28795195b2801d3ec9ea1357c24e4568b10af043119abad3a4aae5235678bdc08f16a56d5ad4590b4b8042843be4c6198c5569fb8b820398a13dd0604791b4352cf1802286223e2cdd740b4707597041668e42baa83621a941424424a61df748c7d2088cf9e091e840b72aa51490dbc7c01a82d
                  else
                    0x2b168b94502eb4af2e12f6570891ac9a732be8d3991d44b1e77020dfc078148549292b5042b5fb2759b81559fcc0580ddb549c8d02754829832e51b053c46062bdbb4ba917a812ceadfa53a83e0cede4d6ea80cab8e414b088c5d74c464411f6540f612621b452e0ba8110ec4a0dc13d1621811411d99762c26b28d32c0c5742644504132420f9bdb7eb1f5d3101b86a06e82444dcab9397235ebb7e59806a9c0f953702a3656404512c4898ad6f58533d63b493d35d18e293da110b507085398
                else
                  if c < 3 then
                    0x130d04c7e4411767223c38ef0b571d0669c3a8c102773924a19388d5b6fef4abc7c6ca213d12b2250b55b64c51315480544af53da46823c76f5884b348af9e26a9c47940dfdd0e40a853812d5d1d7a1b08c12011b92115d570ad3aa8223a77f0945ab7296313e52a9a69540413ced34226a6d158d19f4204dc7c61508c9f32a44901b3993d6ce4a39161a21d4981a56b06e82cb88ea184a2808950ad8213686b148008c8f3b081d450f1787735502d8006540aaca2c6aaa415c973aa2c9a0064e
                  else
                    if c < 4 then
                      0x37644943f80d1b0ab409091002509518c15a0c973844dcb8eb8dee155d0100418101d7725d808491d188a932d4f9e7c6c4b11d45766d60cc407175b16d07953968b838c050cd9c4543060f5a0e1146cb904c4d0b8c6694c3f082906e486310918806b382294b306613308ea401066535946eb254319dac4e8d883aa245ba24117034308b8a9f7cc08072d22002adec533061c400e0438085119ebcbc1443e15f48a970c4d4044719735cf2daf04306669038a0549dc617152d61455dce8c5ada2
                    else
                      0xbad09c05a9d35b920a1be5080ec60e4d74d8434d4518d45de5a9ab295ef11517c30e3f90b6bd88ef43ac1a8a0b3b6da15358a81a7a48cf1f32cc7b4a4b154216d68c608143ac3a69fa08500b394979e5b827cfad49057a434de421bf5a5393ee0e4a50b928416cdc3a86ec727942df997d6d7bec02568e6540cd04e403d140be1454692859720c0c391443916f0e81260d951156393b1a2aca4970b9cc1ba08d222ee2c4a0c1808d3c5edb26ec953bb8257c86c166818e141518b78a5ac10d647
              else
                if c < 7 then
                  if c < 6 then
                    0x13543b37b2819f5f5af1d0375dc70a552acad620b55ef892d7a20f9d6d2078ab164ed162e5e830c3ecd0a6445a5befcb1784a4a52011dc1f995a626bec16df121b05306724d81c986c052e458e849650093005c9217d60c7930113454a02dbd486ae9ed603383656d8849a08d2c9dfd79a855c13879b30928629f3a980806ab4cb236f5a2257484302c1af03af05d811119bb682b2b94243cf27175dcbf723e81b075a640b52cea67cc248c9b004981addd5aa74c4063c6ddb1c0b820c2b81e32
                  else
                    0x7aba6c514d4421967e5c0541c829ac3cd1f31707b18b30ad89a4c30840422578ce1fda7c520849854e48133d5bca6543157e39d042e0c3153e2241d2182d0f0af9b1d1a8dc340032989564d9376c917cf703d9db30d43595289d8935396c46649dc8181cca78c5d6cd58c5dd67e4c1525f815b488ee8551381621807d7c068e0598834a0d6a3048d8b82660656b1519843d40296e2a8b62ac9a51ae4f0a57101a012cc113023a69058828982a3a8168a8d4983a8d1392b1639eb54d7d08710457
                else
                  if c < 8 then
                    0x96ad1b54c802cb22ce8207f01fdd8eccf5d333cd826c0281316615cd70adcac922163e3a949847b008921a901b148715b8b22d151b43a8c1463274db9708b88b18bcc086eb0f7c0624494e85b35f016d490a285f87062b30d7e3df18bd6ac3d24e109e20baa40e9c0a04d98b21550d159aa58128cf6ab43ae99284232dc75f1d8a7489c6cd97385031e0eb4258bc5c86770e3b4524a27ab41807065525946fc9afbb31f5f5eac20b3a20d545b398b994852c9b718bdab60c53c8f4e3a20168e21
                  else
                    if c < 9 then
                      0x8cacf1a70d19d7507655f90fa1af09805132d5a5458cb6fdebd52ba59e6983d24998287f5932fbf645a11ab14ba0b259b06a0d094aac0146ac9131556311d45e194dd8515b521a01e83b744f1f2731124a8e05063804f27ac9d249b17c0942b6428988eae2cb8fe91d7a35a42b359ac670200c1233d9b7488d10c8ec46034a014c5aa7ab07548ce9c782d823b902f4276863db60a6e963a08b1b3eb8ebd0d2cda5bd5c6c202bc009283ed0409113b58484acd38a4182a0848d5b764086989ed92
                    else
                      0x5cf815a0eee5be2095643aa3a7298e2a637572ea588cd4f256ef965b141e5063702d3056764a90970fc37b511d30b4c61b790e04776720df481878062f5416353c334649438b4750b14a6891533c7e64563654932ce46519b825358c9053c948116056112a046a8440b6705db06c092151393c1b31479522ad9c51c7702e8c193064cc5e13bd2d05602a493005610dd240545842629ba9a745118a7cc537a910de5ef49339530cd1af14b152d3cbcdab15e4b591eb1948366299e495a65666bb2
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x5a00387ac6abca4181a12235ee5f9f0a397209e74f137e45778103c7522ea11535e9bb80b87bf972c21c86205af0f344114a1dec98e682c97150ca2bca6d5432a26d54b6deaf4d1a3208889582be0823c28214cc945e8bd8e41e4a974dc53333ccb421680cdad6e8b76c6c9b9632cbcc10002427e298008e987290b54b8b169ac28200c6d46a290b5b65dd344d756d4221e096149d63d16dc4274c1e624aebc22f2a05b94337545e5f7a1105549fc81f76e858b80639813a73d027024f8c6231a
                  else
                    0x2f588119e81a09324edd548ec2bebcdae3abb68c1c55809d3b6ec0c612ce9591378d0a5979be0192d8824500d54b942edb36b8739b3067047cb5eb0ae74ca1335c0514c397af5ea004f9b6e126290a4202d7ac225e153a910b09da4ef92196886d301f6a3396975e3447564213a103a742b4f2c3154d4e74da3d56348394010db418ce17c4ac00088515d660a2f624d2acae238700ec77034d9001042012e5e42e3c762b596a12ad76bec2b1ac48073cd60905e081473e4509ea31530b696911d
                else
                  if c < 3 then
                    0x455875e367a604a69ce9eab1aa3c2d495cfacce089149c8007f123bea0dd055811300d8f1224108fa3a366241884a2ce0fbd623410804602b8a8a8faef13368142619263c885becf01e18357182004dc1117d329365aeb154b5158791cbc0934de975c4619552f2b8d508649a9f3da0c59066d8345c6d0636eec77b5cc2266fd943348eeacba7f03956f15a34659d243404243ba52e88767dcb428d8fa3b9700382b7efac6a8a5936a7960b050d30213408034146136b09e45f59655d8ba8a3cc
                  else
                    0xa624a95570a4a6668949e8b01597b20ef902ecd4280e3cea5b2e5f1bac400271e382492f5ebbc20904ba60281d120ae78eb8da5df2056143bf12c9d89106d1417ad5f8e4818b6d08d9b48e15d2c042801421422606595374cae2192562e49341598722e07c98ca26cd42f08a8830c84d5700c9e68997df5ab629cba91eaa330caba777431c6c7aedba0e1aab10a9ea34cf11d86cd891c548ad2c8475c42bb543b61f503aa280c5b84e3a9156455ed95ea10d896b4c4d101e5312a551bd50e6d85
              else
                if c < 6 then
                  if c < 5 then
                    0x1119a0b8820b455f3a78854610b750f9b0044d9fdeb966c3cb2aab947781fd738b11419108f2d3279cb0955e7885a76e5c22a141068b15335e69c38049e684885c18e370cd83602471d37347509138553b2f8ecf5ab45284d4192472dc5c290c47235d341875e08c8e94e2f0644acbca5c1a9052f1894e3875843465d39540a43c602288577a5415ab09e09fbe4c4a0404830433380de03251001ad169718301a0a0c19845f25c1f3e9ed6083091416ca9c9121020329d15d9462208c1acddb03
                  else
                    0x336af3f32ce7b30e45b5458057c33d4408e83661de62cdd960c8c05136347c67c85c1eb4d50aa7048bb3888c11d74705e04d58bd68402c8248dce85264c9bc4f75291af76e8674427138a04e348774da6c0f2cda9a849b7b09c5a4ba62abca25e90c87127811961690c1116dfa209f9f0a5d45825794c33090ad748c4db36cdd6aa8e1043f5ee22c29aed64c14caf927cf8ea46f4a430b43ac3b16be49d705424334ae05a2004eb102f885960981b25a0ea13b8e42541890ed76e4d539473c046
                else
                  if c < 7 then
                    0x6456917b400627116aca2a562a0084c1d3d0eb2eb977450ada87e7a9bc3130aa825d2f1e82ccbb56a4d06c96614aa2700e895deb2a410949883d1beb09255f62f292f9a9983414426e0a67530d1e3c1254d582089e2a53b204e0c21cba9b05e6c6aa6e4ec4154f47b34b024e0a268fb85e35a166ac2e329022fd330cdbc956c435c6c790da50687367832dd686e5f0738ca79b5a1aca570a59a88a4c50d653e69b3a2c9239e7950b235e7acb328a487b2c5606d08420689646023200112a6c20c
                  else
                    if c < 8 then
                      0x64bd6881b7c3b2a66245e00d6c0e1305fdd30c9520a17de536125bc95cae34975593524674f85a2fd2883c36fb272259ba26e97d653591d74496b3f9a841bc40ddf1616b5f265466e15973438e6a42a2792141247b641bab25e32f6e9aa225af12101f16422b84b03c7d7a61706257dd6eae5bf4051db6184e52648da13f521cf9b0e0cc1800deb525cb24c75ac01b186cc12a55606a501697a1251490e9b60e54485261f0d5e09c0c0dc01b8c6b2880792b6564de9e3aba12d148ee965a24656
                    else
                      0x5e3e2ca4178f092c6563448197de0a4931758e2b209d7c947ae56ec7bc35d0c44b1b47847811fbab0aa65c4a18d8e35744b4a1f110a421917ac2f23244e2de1f6aeac56909512cb97b978aa4a1960a3044450b4804eb0540271224a6f05c262bd5100e71eaaa902c5c9e92d53535e606197ad33976005e93654da8e6e49214f6bdf46721198a4121e59301b826e076039156a750e4643aaf24502a201841720037040a35187811b746317330b6c501813c6c0b279e21771e82c6a84b4784e0521
          else
            if b < 3 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x98593d08f30aba2b3a8311241faf684e0cb201a99a5506758a545e9e217d34a236962f02f1b1cac0495966d95215510f490d18c870a000a062f1a8f100d21b2e7cfc2ab2ab3082689288358c4148511c5501e42079548106a365a9a681e2f127539d1851c546e6cf0e1d42adc187593c535483084ae8bb3f69e0522289085caaf5eb15d39c932ac3c80e2d147f501b96e12e0aa75915526d8e87b6560070b55dd0bca8e5ec154c35632200a79752d18d20abc3e61d18a731194396cdc536915d0
                  else
                    0xc448d8bd708c32519d2fb77e91cb4bef331f0c2cf90aab19505a99e5cd801e4a909d414ed64fa3424de4aa0726449c53782e845086e1ad84d1a1d02d1948a6a17050620888358118ba48c0b499696daba75483e843dc608011a2bb34cfc32eb58d000b0350640e1350a645d96b605bd38a4e09172531e8a704af087e52b40744889a3c9da407c1b3b4350d8532c2c5211dfd64090bb640d24a66728ec369318ae037615394c68511d1a5bba9125aa57763972b188954502857766024f511c70c
                else
                  if c < 3 then
                    0x2601958a8c6b2870d26c8470a92e72146b9b489bcbb8222286c5d7a31a5c4230d322203369c484aea18810f6906b4b9e49b332698933e8d39ecd95bb92d90586cc24f0f36bb1a4aa2bf25614186c22383596504a6ac2180364663d0a0e5b1beda3cc536643f2700e4a6c682b1675849cbc6c6b90aa1996876ed001cd5b3b00b89d3263643a302642fb82832cbc6925cad567d7115ebb1535e05a16cad806e2ed5f2070da96c2af9d832119488cd30d536645fad560be223944b851c6360415032
                  else
                    0xbad50beab5673922f5826742c38140929c658706419465d192af2bcca2b5d4b592c5d60459a214c62e309a492d8235c29f18ada0132e0814414aa836748cd61f3ebc33d32a2f4d4e4477569cd9930cfa6aaa525e3e5164a14605c47ecea605494bac98b685e37691bb05793d6300c8277c5583c484e8d74b0632778c443b88081db835c901205cbca141ca1188d67da36146bb980409422b1c0c268602739485260f35b0e24800e0838170d0926c09087de25085d20fbf793d17af9855a53e753
              else
                if c < 6 then
                  if c < 5 then
                    0xac092ce6b7510412220ca45156aa6cc82aa4e049089368fd61158b9c711e5c76ae2c8f036539744f92d3a0d870a613c6b492165c77ed653aaebda09b435dce6ad9a33236ee48196580e88d959740b8dad4301c1127680199ac5c3ebd59f94505291c4c4d7538f70b219491c462c00931bd02bcd9a6812dae70d3851089a00a15a829afda3d5cc091b94a1d5310e89967872057aa08c3c3f6014cc09aecf5d31aa250b4587549c150666a24ea46e8bf6744038886c18bb2e203010a1cd3274c2e0
                  else
                    0xa66e917a2501d6b3208538238bcf274a69749709d99d51e34362d0bb124d64f690a3c140e6322413119c38a12cf4f0994bac6441a40e6cd4a722c437932fa44e3590d5e61e0517705c76a805b8897514174846bdb10ae3d1c08aaa146569a791ed00a0303d7a116fca4422d997b6e657863cb0d307973088229b59cea340123ad0b1a387509cc2ad8403c3ab0ab8b29058042eb080786ae617035f293ba2889f54823e18e8ecc05f2ac99aa5ad65b326384040695f85b82cd2daafcf9787562ae
                else
                  if c < 7 then
                    0xc949cf594dd5e98a8e069324605581690b1118f2a9d1a417734ee466b4e0114e56dc27a31ecc184ae3e085c7272891a20b464ac8892963b240a18d3cc80ae62d4ba89844bb446ce680522a4bab30c70e4e3d5b03b7af3e6ae9f449c35c532afc2ca50c2e1e84f1c15a33ead8626a81f017d529ad6e0a330e1b2528b93b7416534ba0e01826158c2f2ab8727438029c50c151c4979000143e25fae39b02172408d0d080583274f5802da846a9393a626fe643b722f38b541838095a08caf18339
                  else
                    0x2aad3a4094d6295500a4a4b6811852d1e13571a717444eecea8def080e92804ac7295f773caab71018bf472af9a0caa5cb524cf31ac6eaa4bf7062c735d4b3aa2621d003e4dbb5465b3c0cd2007686c8e425985b6e4ac1162a8fb32684b5855143a56cd46951695b3d49647b4853c0c7891084e6e44582012ea8f8cd668dbf0a54d543c6cc098029ca862fc1507cb0872d8a1458e458a8972642b930442940eed71e610180cc058c396c521b68301424faf02b129149435e6c20d4ec197aa2185
            else
              if b < 4 then
                if c < 3 then
                  if c < 1 then
                    0x9d809354a59ddf431c397b2a170baa9c00c255f034ace14c10af15d4aae542e08c542c6319d1304a1307b4896272206c193c2c5427d683d8265dd039b389d35b393b06a488804eca71fa52dc1a132209306ce61ab37438051254805882c15813d5393eb9805a87865c380e855583cc353ed88ccb43905b90c6b8a5c70b600c8ae9eb6919337c3de0c3a89cb4866e8b60a7a10a161e54558cd1db3b1c8063b79a3c2ab0a3630faaab9c15cde3c18ca761312400355dab5a8c2b0966c35d5239e93
                  else
                    if c < 2 then
                      0x4874d9c47818c6594e8bda8a99295eaeaba4911ede1eecf8c0cf08229e92338568d9d72b1c08742e6726a4550187171ccb46c01c88a78ab7c164e325f152d67b34510031412584f91cd22401087085cc07d22f59511899024a0a578b6da2c365942b4e72db690c22aa2c907119211aa79eda8801b64c07a6524a17c18e503c42b37b65c80148b4f54ac264062704ab90cc2fb51e8c18307004a26d0a042b6f498047483126ae261320282861d54537bcf859348ae39f465959cbd711594e265c0
                    else
                      0x31158ce1cd8ca03d1ac872971e1e9e6624f8f685b7611eebb1a86b47b68efa10aa00139149cd00f8065181769aa7428202297670eb33e4428ca981665525a146b29c45c40e801906edb0572d40a2b5b814720cd69c72a5760311363ce5ab760a23a068e4707686d185bc88ad35cb6d1f6d085ae9e8dd043c908b748cced28b418363e169b63e6185c2cb85314d5d64d033eddc0f529562aeac87bb78625af21ed832b95d39f76f86a88e5c6b25812910926be6b2848036102a7781518a5d495cf
                else
                  if c < 5 then
                    if c < 4 then
                      0xbe3d0d3895c00d67364b78e5e707ae8814c297c51f832cf159b4874d38d9805c0123192ee5bc770dcc877d383df78c97489aa94b573446b74354850ba844c33a0a88f701d0ac44f16605624fbfa51504e0a18f32932ad31729814848d472649382cb472214d8f25a45ad2dc087a0d619541e70226961ad616d891a701caa231e288b646c332ce462134285c5a35d92a1ca2edf824c787b729a0e24d6c85b33613d02de4832511c019076f601895a0eb8604297a4c3156eda709166065f301400f
                    else
                      0xf368a98534cdc163ca2e343e34e4d4e7b64e4edae947ab02449e32245463ae5291cbf65066bc41068daae4b05c4a3dd0519343410a64c826156c548d2cec302a02269ae0eb08630f605f65b47229a5072032fa57681e297a4191d12e51af98e12a59c35338aeb57328604d5faee6f8a7c2540e6d7e60b8aca9bc66521ae48b2d2a88e9fd6113d2cf6ca1c279a9a9d06d24c390cc0b8d42fc50b8922c9e696a75b4b06f2b9d6d13baa5978e32bd68ba1725b710a1fb12d355d5442612d0cb6bd3
                  else
                    if c < 6 then
                      0x6b567d8607c202bd3cb20870d2c50a50544727461214648bb31417887f42f1fb6bdc9daac881baeb979ca6fd69686feeceae5e6cb6addbcc44dab94480ec876e0541e1e2ef499f61f5e472df8a92dcd2f60de109973cedeb408f4146364ae3eac240a6ae1d9a92428c64f130e92ce32e5b6cdc892d089b90cc9a41b00c4228d28290f25fc1c0212989f7e0c59b5d72d66a010d38eed8a7b608458d666cd0f6893666ba2432ad2284b960f931f80116aec8d51b141292082044861808c17e897c1
                    else
                      0xbaa00276b5cf87b57958c2934e047958f2f824c2d006158b80366b3a02b85a9b17ea280ab18995691d9d48147b5b91088d3370433bc7aa80280cb56577c84c188a12a42713d797208377860d93a5369805f066e00b590184210e258b69986108c8b876d1a5b2f24ba392cd13fb41493245657c34280a27804ae04430d1b28291284b106e88b0c2a88a676f969c2944d98b4e2ca97952c472112bb8605d8b13ea568c4a89372c87511f76bb638bdfba86215c3c00add57558b8b9411e3f3a16748
              else
                if c < 3 then
                  if c < 1 then
                    0x4464e0a677d7131a1d28f083e45fae7c9c26d50d840d163b59981cd93c7de509abd9bd3efd73e90fc9976ae921468d84c7b48d11d16a23e005108c1995d68b2044c3b571aa1b830169b5e3a7464f118b72eca047885a081b7418062cd052e0d793274cb2b0ba8c03216330a292d02433087c1c6ab5e0ad223dc3826c648960ae5088d152d26f45a292cf41a76349a5f8b091be9182ecb555159eac6ac4f8134c0d5cbac8792b2bbf2acde81708698a16ed8a486ec2deb44decd67656c11e608b5
                  else
                    if c < 2 then
                      0x152d2c7a07cb834e406148c62d481a912c76b5d9460f0985caeb9d5ea0ee733a22e21a3e323120c186276ad2dbd602a2bd7c444ba86dc427a83d08770ec12e20b24042488edbb944e8709299475d6d628af54d9e35340326d6edde5e12e60c0c840b90a0d2e0a069ddc10998d1281fba9d0691181292af0158bc9bebd8934e2e8b38b009d19005916628a8b95c768d17f641dabd05eddbe5cd3354fc4c09e7edc56202f382ab6e0332619ac1d6ec4600e66347f65db100e8744bf6a8603164883
                    else
                      0x2af63a4614a3526f2983c5d6001722fdadc892a8b71a352294e189212604ea81f71e276f62645b41dea629790d14d1148c80485be9a4a6c030221ba18e9b092919ec07ef418b7f7cac27d8214d20b5b44546a681127e54798ee32d8162bb2bc7995b3b41e0e22f1918914e6378850c3ba0e033e1502a9152f8bcb55208b14c11b0c7a845946646815543d2ad5ee2c83563e89828361100525ea88866c081eba73b7b06dcc64445d472fa456577689c66728b66b6c00a73755cf1520dc54a4e722
                else
                  if c < 4 then
                    0x524d43214c5a30503474b1cd0e071b8288556085525ae8b338649a9204f9e526527013b70ecc067545a41adc32188968165eaed8cbb7831e956e52aaf00233b642323a27a6ae082693970c529c0caa1b3a2ee7457d5dfae8b653aa6c7e18c52bc1413202fb8785005e64ba0348f46a41be7845242242383d8084936807892f048044834d5fac40abc806e489604e000608c096a0627195560bb58408ace9b6813a24f0a495c25a2ab8f07a8b70c04872644bc2312fae913ed3282ea2191e1c81b
                  else
                    if c < 5 then
                      0x9c05a4f463e2868352da2aeca95280c01168a05faebc42b03ae5845ca4d4d42552a64da51e6d427208877ca1b022f518931afc2500a0ad347f549bc947c51e509838f8ac4036986a0159acc0ce33828893370fc11c2acc0b30b0336111d9716751aba411ed41525cd72cea999876224b3544bb9824cedb2b50eb126ead9408dc5843f186b744a8321157d9045432b45082ebb40499616902c8316e36cc54ac5cc20f3dea7b2d4b47648e93b8e7883805588016032c55b13ce8710d2593829e2a5
                    else
                      0x22d9fb4b509a812ce8b027b5c30f67357240b1e186a0ace964aa1a86297043fb2d9e5d86ea20e970accc14446a01038d81b90a91aa321182aea07c4701201c6b59eb5305afc3be2a8988d22b4122aec2e1b0aaaea9042cc10e81afa070a1885306373d08fd6a31c6163cac4d17b2181724e4685591498d2360695750e54e5e3c00d0001dbd68bdd8b64e9fc37c0c3823a78f41392de1e46d3009260eaa143701c3988d4abb0be9a9ad35f349f3e5d94c6492516fadc3951c6ac88459bb69300bc
        else
          if b < 7 then
            if b < 6 then
              if c < 2 then
                if c < 1 then
                  0x52e2bddb2c0989131ed4a549c89a0e592b6490280c54fd6105c08d071938bd8acfa8329ea014c04846cf3f7a2ce96d23a7b7344b72ec97a6bd5a12ec16a6ad90a43de54f48b580e8d096159020ba6abbd3ce568319446a76c248a0584499d02a5154973290830c8e985ee095322d88c87c812b445111c368b9ea4349eae06ad5432151918e343628e890a5bf3d2444dbf165ba10ca3b764c0b01871c2323244e3160b15429d6d0816c060872e2699672da09ea511756711025840beeb048e23da
                else
                  0x4c609986562c37034a412bc0c053c0d17d662c2c087b38580a14a4e0a5329a0baf0c1c928c8c66e395109c729c54ef22dd60648d54f827dc66169db1e7840858b288c2ea0698040ce3f3338a2daac1244aa22ea2baf81930a3cc3540dd4949d658859d4ac963c7d90d7a2c5122e9f003861a2a272d932d3666557163eb94b0e013fa670d606a768d87a7905a8f02344bc9550c1f36bba90b2ccd760f0271139816ac3ab8f6c7df83124a9962d36e3ba6bd59e491df1da8eaeb4af28b4c3c6ac8d
              else
                if c < 3 then
                  0x9e72e4c44914305e3942bbe88052a105a1ca839e913889b0c033100b790019d256830a0300b1c4656bcd573efb028b95894b719c8bc06f8e14e100f76bdadf30bd320271095641656bd7418b8b25814426b312bd3c986dd525da469c1aa929496d8e20583c200e86c758910130c864378cecfc56a612521c118262321f17180a758af0c01d405e248a27a3931279d1c7e9da26b562bd1a42e31a2089c8e5a9e2582d2200c2495aa30a3194554fa4926a8148b00a675d930650f7e981d8ba08aa9
                else
                  if c < 4 then
                    0x18c0b118e6c3c94ecc032606843a1ec4dccb0aab0ba33cc3290e00ca5758d83176193c70adb231ea99ba94b8042a75e43757096c3237ef47b0182deb210c142d6cb8a6b563c73444bab2170fc33adc38ba92c8c3b2f501786083577cd0db02930452801e7341479bb21338e13acd26359c50dab4b3d50480d6c57b224ccb437229e9712617a60ca3721527c090b8793a92ee43b33c5cb7d56cdd7d30fb9551dcd562557c64c1a491b85d7808eb2e3e5960ddbb44ac9964602c90edd35b9a1eacc
                  else
                    0x4c92837bb7a1bc48b1eb4bc702a80ec1689b1596b9bb6885130f1a165430090a774f358eadddf40bc74e9166b41b00e0a60e6d45c1ad059c44693054d4e74b15262502874ece8c1a7cb1af9638a13831d6d6dc80845e78e16f63ad4516cc9256adde0b820c46c02e410540f54387120c2f32ea0596204b9845c9a681ecac6d202bea8a4fb80ec9d946125f2f90657ae4a1249244d0d11787c4b2a8a4f5d6231a1a5478fc800a4c07290a3056c5a9953e65e5c1f4125b187679a6d05d5028f5d91
            else
              if c < 2 then
                if c < 1 then
                  0xe41f528639e4f04725412138c3fb6b2e58927a53f729195b218203f314de1c90bd1466f52ccb0ab2c3a67750942b349110e4a3000f106526111c5f86ae221b325b2b1c90242bcac059681ceb3112d1be1d224039b446554ae2957469125a9b4a0a3353cdd590f4cda7e79bc60ee51cea4f9499b769c276112a95722af2c486d30c5ae8a923ad80df3c340272e82fbe597271d5a2eebc003a7342c21a17beee30e9f294013e79924a0ee618355c84a7b2d559b8eac313e08d0c713d94eb2d0a17
                else
                  0x1c5eb9c2f29557ba0a2ba64b87239f0e25d12c218986ea74b90c49dc9671bacbf7af55602a1370cca51896e8f08560432a017489f34d085a5a88083b064f56ba7ad1759497820cf9a12200c3d751351474ae8488111525b9e60ca77c1a9075c9d39774f1a563aca5583e011ab34545d098b8f5e850a7d3c0616c110c4e8866680df15545cc6111f0b1704e223f6e886644abd9753103e3718c82007e23a367ebd36c783a5af69dcaac74d215071d540159194105da599b7078d2e6d33b1f51abf
              else
                if c < 3 then
                  0x69516dc34413044059302b08d757597e59cb435abf3a4e2c94271a950c9a598aef6cdaa31271fa300625bcb0cc01eb17ca60d540f2eac28bb671c57993d14f8235c98b7619c193580d9ab34282a2b1da0a275216a4de70f0af8c003cc85df7c7a3dac0f179f2464fd7ae525bc6b5cc002f3dccc014aca758c4aca1b249274e9962854c10b25b4e2dc18621b02a61cb256081b1af24943a85e3923d7a4e0808e3127a0ccc734cd98804c1bb96ed291298816a884aa997c0a8120451978c2b56049
                else
                  0xa0c4a9e7ae8b19ac20bb1ab4d1a738c4fd18f7930d8ed2d4c7d0e5d5bcfc9a5596d4b15529e2a1e841d61cbd0911c75e9ea50cdd41b4034abd2c14c08aac586ae5b277e81d382d3052f153ee46645e831a80954800a8e3c1331e90505a2dc50bc04f8ee01a9026688c9d191ad882da3636d8580080dbd1689dba1b6c96db580d1a31e6eb21acf4ebc3a202023b045a2575c1294e5d03a04d92993558a21980ed554c1e85260ea59c857cbb39464d3624667aa22db00db34a4d6874ed914961054
          else
            if b < 8 then
              if c < 1 then
                0x74525af847d33d8925110388ce4d3966656401c80d58987420e064a94f5d0b0ac2d40f7ec9d080c8a080046854b692506052413347d3e092787f02876f87324b5ac27848eb5d5832fd720b9f092f31b4abd242a430c960db0c9e07b512dc0a661e2eb2ba6458606b547a8e8394b09b0a3c0ed21b89193d62ed5926666652913a13e16c09ce6254eae526a5b30ae229b3a260a53912c9d60061c162bd2925d62d4a488ac1762c158d721af22ae8ce9b5224b5422a5c338766a1f58acd22a078411
              else
                if c < 2 then
                  0xb0d55ba6ef2f4a9c52f5abb450de3e3ab4c247602f1f4ce555f4c85f3539fc3a40e48750baa2d1282721c03db0d30b16854311f300b40047728af1c68e11acc01e04104da29b0abee59ab60b02927dfcc64f68b7a249439711124f6875d87534191e057281688702807b12b0bb622cda8671eab434ad0e855e03a480e0920641937b4806ba0c8a2cd6210185a9809b53305eae736008f6ebdf5d375c4121e5d52b4734d853700dbf476645f668a3d889529d08a6693fbf2488d453e12424e99d5
                else
                  0x4328cb79e9139598e279e8a04db4c05705c28fa420ace6fb04d4c9ab3a787c688a53461a490886ac48c708f2b007e4d63b365142778b23dc583d3b2946d890b88e0b38e2d7263c68fb808e135f6af66402e089db344c795140b02b791e4b02477030b6c62a5275468564d8f5b3454ad42835da76086a397c1055d01053a38c91a9d52b5cd26a11c138ce06569374ea64e9469bb26d68f5b0a216a6f001d10767dc78baf116eb1c372b54435bee211f3761c92b2e10ce270eb9db0da485ac7d325
            else
              if b < 9 then
                if c < 1 then
                  0x7af67301a746c818a6734a5213b28255a1b57617af2e420566e428a7c142c3762709585744dc950f232ea46d7ad6860adebad572ababcfbd5118086170ed15710072668d23487881a1f7c918123cd0a4eb2143b42b782b89735ae067048d20942238655ded50f10e3e1eaeb21311239b6574604082afa3bf185980f46f35086442b5a5e5d57f421293019f4b1a8e39505446b45b34d0bbb80ab6347e181320a85a770930cbe72219806c3c42c558aa156df486704fc13a4c791acf9d33bee8edb
                else
                  0x25365df9ed10d91f513d1be2a90554fe54630c16800f1a6082ca6b380818b2b4318294a4429df0e04444b205d99aef17ab808ab398d1a7b076f1147044aeb30258e954f79ea3256d32f72ddc2218410924762d2d195afaa60c151e004841d332cc8b525e9d14e55a98430dc5cbf0c48f8b391a55cd1a3b5d74228bac52ab308ec410e959a64a2704b871288e96b1208833019840e2e27348034f7511d577e1ca2b06a20a84278814761819e90684ae64ad65000bc30f28f1e8808b19aa1e4d746
              else
                0xb50a7962e99298a06551fa3026406826ad61c34ea000e1edb521d7ca3b327864295c56a641aa854690827d7ee3a8931f8c1b055071326e0292cdebf58cab295a8d3848520136b476c2685157d5c036a0214b17955cfe79020a51912840bd226c1e17b8c4b400c4ac034949ac4782c654236d3317aac134415138e335263212e1ad12e0589ab81dc1a6d301075528a289211f3d9510b9c75116a5577474096b51b36b742cc4876aa6aebc725286f03b2f0914d152ed3f30206495e04faf1011211
    else
      if a < 13 then
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0xa2417882d614378f75f56a2d6f0e503ca2a4a6551f107548c990ea5cb6b521a9b727cb42f0ad5674570046348d96ae9fbd7b2299679096d12235b8c577674286440bf082d017bb4c79f114582a94ac7255535f390ae54455342f9781382de8c22e1f0e8e33824ad259a54e98e3d11e095489eb91d688b024ce09a7ae0950885641b8492dadb4947cd248269334716d6294dc3c4c964de1b71b0f4ed2dc43b2574b4e904a58571681b24dba3a3045ca549ce3f92dc002049304c8404f1e93062db
                  else
                    0xa12ef223e1a156bf462dba71c4094319f3ac10420646a9d5a671d3273c4623d62f9aa90f70c592ac4c3c1d162d08a6a8cc9741e3a7eea8302c4c821496c48d7c5620aa52202b6256249302cd54678291c44e5edb5535207636b03d6e51ea54265436ae7a881902ddd4269638b7681abc266680276e97df696c54600265e045055bf3aab05511351a91f49d0c50357011cc15b8917ecac3c4e41188251549b302d85934d2f32b9dd81cf2abd98c0383bebd9928c95bb98acda601922613102528b
                else
                  if c < 3 then
                    0x414f04f90413d34a783cd528973cb13140c1875f036651c053371d25be2d11c5164610a83ce59356eac31e41692a4eaa9f463995f98e5ba8c1514bfaa9659e10aa1a596df03c324462a8af1ea29a3892d2c91bcd14ea80f82204be44d609f5f2943e5b2afa77050f8f3a7921a002d6afc018dc1b044fab3b1678f743180004f93048769fabb3719882aa040c50585d79d59cdf7e8e53b010683a1e083a690c6bd8617132542f5490724e7b8276a54f784afdb3a6e9136ae658389092933649e0c
                  else
                    0x58f56c1ad0d0a23e56e047205bcab6969585a9ec1b21102b66c710034635f10946e55590a0c4f9e4c28854a9fdb8c2d72f117ec96844a3cb180a99790753212428accab765b711664154f75a8f90a1233046e75d043dd5738810d0bb04f5d892a7bf71281ca98e50c5432c55656906e07d55d88a0e66df70f67330498a3a86ba73862e2a5e24ea01c1c696a0a8089218afd50704eaa575ec0d34552461bb5529815c00736794a95b6f1ae041c6a9d2b1096334ac06291b650b907501d2b540b55
              else
                if c < 6 then
                  if c < 5 then
                    0x811cda86a0cd9e43240dc2505282b0f654d830141d464e5824d392253125c4755266976e9e0ab20941c9855e653b07579e5ac53c5722df3756a175432b04d3bd64619226479f86a561e48bc41a82a29db3884a8612fc81a88769564cd02482b3431e1a8dd820838a0708362b9085ad2c9a2a4b644d972e4124c3c0a5c30a72ed347025e1c9495859b630a793ac4e1543864b5910c938a8c3d802629d98c70083d5694880a2eaaf07043cf30070dd2b50e6ed88778f155c0c1b256bc03a48ee70c
                  else
                    0x350015157391acbc32520587875b4742d57a210c9a30603601c386544e3edde9124a1820850c37e887093ab218764cab018d29faaa3140221c31844670279b2a40b53737ef2a728a7aa3c011379cbc1cf6522527720449ba83165940e95a940cd195770dfd11b24ed3123c9ac79213bdb02a2ae546d9c4b8ac68b8aa8611ac6112ebaae92b7cb96a72468722b2da628a40a90e31391de8ab5c1b32f97263666d5eb148c13970a413393ebdb780d519be291ce1b49bbb42a41601b38c5d0c2c35e
                else
                  if c < 7 then
                    0x6d7d0e094dc11b991e2919b0454377100d23375b8d463d0bf450c3482c364aac0b2db60f365417c20d934a92e41b25878ab36701d58befab58e54a2569e23f0d5cfb52a503b64cf265a50f970706f4b41008ae5b52ee3af5109faa669ab99051a155ae1eeb06d0d005bb6cabfc00d14d3d74f574435a234d70e5a24f2c89a74c1a66ca190995747976a240a972e4bd6843acd0076e89f14a87cf72728068a10ec54431fbc13703b22748540baaacb75684b8eaf699074eac1d9232aa206b317c2
                  else
                    if c < 8 then
                      0x11681451f02d18860cd9c0ee440267004900d1533d91657495ceb047716ac530d706857f50490615645d153ee9c34a629050ba7c0581694e952ab58140da80882044e2ecdd0953082ba11056811b7065d329d82e4efcf21b82e1c32ad440792160d228510264e94634aee93593a6174f641c613782c4a64e817cd3b4c93ab54629d7e9ef05394af5f280512d5aaa92da71b005611a3072b7eb37553811a8e7608d0e89c469a2583710c89aeba81cce450904b1adc5223f3dfcc12190b23ed8e43
                    else
                      0x360844b791444547206807100227a30191a4634ab08ea6abb5eb520b2f217bb3a2a2cd96c6d4d4636d5726084a94a36b3c20094ca1aa2d4082a9a9140d4ac38a4a01f6d0d7a26320ba090ade5e16d8cac8a0e3a668d1f038e0102f2ec2a2912ad0ab0e546455f26398505970d2ab525d2ef4dc87889bcebf6400b5ee521c60ccb8856cc73f10edcd77d0698792fa89950dd1b498bd6b66f402d886e9a60b679093c134dd0525ae51480010ab84814f9e6581b58ec31c21606a044fce00731d51c
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x6f764c84f552542cb065c172dd217f66b9c904089a2b08fc832ecdbfaf1d901b020faf70b951e46f59312971316215923f1e38635420415340c5d283650603455ac0c5ce2a27166065a3c4698a79212b82048b108c21fd10d39540b2597160463041b88012caa4ce1ca76870d30dc9ca4140059643148e191895cb8e6b9b5ac4d394a2a986815ca4f0c145ad31363cc540014bad54681becc4b02514e283e12c935aace8c903a30d1c729c6302991c292450d8701f89836ec019eba50b1a7814b
                  else
                    0x725954516dae157581b1f9461c147cea1588f1ee5cb29d8d9be642a1b2182b07ae284880e81bb19798df4820951144df9e98d2f9d1d707b27ab824d8c56d1b7688de05032eb0a178e3d357dd3c981d80e2a8ea8d8a9819db529c0e6692db0526aed614d2a3402ca9bfa35c65768feccea2587a4b0256157c684a48cc5a15760c409425031370468b7123da8fb56d396738119abc4261d8f482454435b2f176de0eaf0933bb2d27bb9ca2120a04550c9e4ed8c311925a2c565998515d5340341cd
                else
                  if c < 3 then
                    0xb6b65ab5a4952cb128cd58068208837a329a538a59b2a83d42cfa7db0efc02cb0d0ec59cb64404b6942aa91af149b66b3f2a26ba6726dd0458e2bd5b4c514f9e8abb10a057a1434482a0845b416d065329c3485c7c304cb8cf413ab5526bf224af4faeb2627244553db554e94230e31538921df7a769411621eb20f5a7a472e92585a420bd00857b51b488c566443848e729ba9d0042978daa847535b3c4c427ad1b46fde2e4869c7c416957938fd65684cb623693be99803a2783c644ba1daa3
                  else
                    0x4256e8b4e6a2bd5cace8d2ee63c1483dec812fe4584045ddabee5e3f6471c2dacc954439454405e8a8d96e012a0aaccdb33f053927cbd11476e940a47293d85cdcabdb414a554cf10323e21752553588ab6d88a3a6e9d889d792d776e98012f6461f2ce4eb686b9d0b26f87582761c9d3efd690364882a6f468ca283134596ee62a7ef4618280ef57b404a30aa6d6d96ed912712f074e3b6e52a6d1df3d3169696af548c91f65999555c84a7ee055a06fa49ea4f10bd2a054ca24a52b35028eac
              else
                if c < 6 then
                  if c < 5 then
                    0x86149c9bcc5b5315190c88d82e04a34641f081ec50840ac5d6eadb9002ca0b0091983f52c191fb7590aeaeba8304012a30403a39986358b6be404b3604c62f617ce06a37ee4e7e7d5a01d8089f1ced7b603364d46ee6e3ab2d5eba9c10e365f354b612ea51d3566fdb584e0a634a16cc5e344c0968081b751ae43351885e80ca8c35644bd05c10bb6457a7307ad57893b287ca53117ae2f107e0946efba4e458cc1f689383c3a2895a9afbb6f3811c3cce51b837202d9caecdd2ae5d0aba4eecd
                  else
                    0xb0f6d6089469d6a4b26d4b3502299424f057448011bc2812aa8cef9d347c81372f55238a6d90802d9a07a06d0a23b7e2db872d702143e3af841d4d58e984b186c9ea9692668020805c8626c10d5b5a515071910da8d68b1689db9ca098f23c059b832e66c502018a265e1891d9702a57a2547989e4e1921545f9a775041396ecb391ea90d92f1c69b781e00064c0ba92894b846531e28793892533360b9acc6cb83eb8ec7293d5ab9b6a4344af295186a08228e3a4a2668468fb2821064570193
                else
                  if c < 7 then
                    0x7119ca52e1e5457d6011d9718cc497402863d0ca4c3f25c39381ec1f521e29187315c1402d6265a155552b756011659fd97f3d1356e562989118ad97a79e85b582636b16aa0a9eec2d386a171c0e12c3f7ab2ca987703159d014257829434ae35a0504dd7ad1e3cfa8aae80d22812e5b2f4833480343ceba14f343d588305662ad40eea7a475545a6757eb8b8874a38154153f8d45b0616bda91556601758d06b79431f2e2e0ac0c03781b6a349cce48746602c06c1086350a68d4edbf16d688f
                  else
                    0x3a264ca860d45ec03eeaa7512c5696c9550014dd822040631976aa31103e1d1864daabb0ba58d7948f31b90853d066494968551b75d0eb5dbc24e1d21349b616b9c360292e99197e7ad18748159cf1ad988edf232565e8590d24079f59d1f4e9ae066d664c58aaca2b0c9a8bf5281b350e59233465af8639383d11e74b17375120e75294c2895d2494f1c38f0485c05ae443491636bb6bb7d50e22182158c6219a5654850841d93f3150d908c7a31a827e2523884c9461093de5c80aa1b9709b3
          else
            if b < 3 then
              if c < 3 then
                if c < 1 then
                  0x193515e7a726b182b8f858c610c432a43530a4213372291c4a84962442ec01c58f1403037519b7efb00f40e1a5a2a5455674fe6cf2cade8c5502fd67040008bc5518768f8b84c1826142848e0922ad8186e31321b31068c2aa50c5b80943f32c969d53817ca9e9e1018ee06b3ab1c011350622266a9094264e4be3415a409379188b47985c9af9fa0342dc347e0192b312a21773760133934dc2b48572caadad987e9a2ca222a1bb0a147a82c78d1c16d503b1f2a4b59292b3a5c7a130aa08faa
                else
                  if c < 2 then
                    0x10a0d9f7a54e1eb0925c1ae540dd6a95d49467d29a2c02198414d23a24e6e2840b18435a89257769c43151581000b446ca306af8f79698ca0ae2714250598c714c0553215906a13282f9f25696292d9977a3923b428ee0f9eb4db41719ccf1a81e8a0045bd466bd1da29195547e7988f08c05a168e639910422384820494687902e161a4a24936484b2525823e4cc3aa01cc0e8e052bb30c5b3e260594e42b003136381de622ce2f676cd147c0e53806d5b9ebc81acc93817a51220ab9226954a
                  else
                    0x5cb52c636d2f4f99414d0a8a0241b8d4aceaed9cc6097e94f5e12f39171142350fce09a2550ac9c9eb839a0aad83c29f038f2e9c99b385a020f9b2b597e8a1aa70955098050460261c090c45d686e23c9bd3e8269a3e9dc86ecfbcbab09a1befa24928a0e51474c1a59e4c91d3c91a513831dd9389e70a600d60eb42d78792844413252429b92df88208a92284e2a1e50d805d152edc3162558636de6173738d321371c21a458f4c7f72b560905cdb6d71b548b28b9e442805d4f7965eb665b20
              else
                if c < 5 then
                  if c < 4 then
                    0x8b28605954104aa4d99c8b51cf3f7ec4c8c930901e46dd8bb534a2b51812d4d78a2eaac06cfd02d4279c6512a9f1850d2e969cc027e3d9245161fa396b581338d848c74f4d4e5a5945e9348c823b0eed44c7405e6b4c2b94879e9389090a5a26acaf5ee6c4304895db948a42c8ccd95003442be24dc5ca366c14f12444ac901f05c80b88534f668363a52383a68971eb449f80a0cd286370462e94d59dda104b3480cd83c4ce81bfaa04b290e98650612214658c5329991184050ca0027018446
                  else
                    0x76d5abd26394b667792423578f0c626e1bb3f01e47445cd106c1adc21c518825820e2b10ae8b00c48d586f6154abada2140cc404c72adb85b4312131e38ecf99268cd16968cbb91d89d954ec20145c79d28ee6cd1a940ce2cac43ab4aa7a1626ee0a30c6da01029f8c1d3cf3b315181a8899baa5f45218c01eace154153630b831e80661816699d3d192669135128b6a366cda12cd2b39c90f4c7558f2a90184e08d346d76a54dd46e354291f44915a0dd4c12906f118e20550514033b7144a30
                else
                  if c < 6 then
                    0x5d0810604f601aa2fc148805493ebd48fae630412f7d6573b85246cf151c3c62d7e55a16e569176f4c604d221bd307028dae9145f88fe33a04e46da7e142c90969bc71d6944e220c3463b06fad1448b15121c8aa0644de03c9ec0d3716353a2d5e0dba2e93e16ce681a2fc1a72d4cf89008534746265c23ee810366ac4991650f3c008a5b9360d392a0703bb2038a940c6652776e960b88a1190b93a2be5604b059542627a93cc3852d2b5d6ea5328ba29f5e5cd8c3e52d63347cd9cc328352ae
                  else
                    0x515484d196434e09728897ed2f08930c7dcb4b033f0c5914f032abab41599596882edd328d2256ed6b8872caddb382c920a6f0b1a1172106bab971e9a82634616c00d46b0ed8b0ae1014cde60904b85aa96067d21311b336b6c101b2f8ac0746cea10e0aa2867501e0aca0e1a915a20f762e19c5085839b83229a3e94e5c85550521c7ad19391d79621189048055789b636bdf425d99a6d38e2d6cea38c981c82944d8a9320cd04bb029cd881295843eb895780e2f12b574acd765ed16b92968b
            else
              if c < 3 then
                if c < 1 then
                  0x90283bb9499fba6778726b55e49e6b66d84866aa2656014824cf28174f24e1a843d72244858b34b21040c01ccc2706933f30fd3489f7685eb22155dacd07522966ea316c292108c96ce457454080104ac60ea8dc972471e9e9649d9ec0c17045040e0b0291ba45c9d2455cba97f3cf903eac287660675c00d09d05b1a4c510dde9c3e00e3e86c6ec26651644768c18f28de1885658b41bad2d39bc5eb30083c7d08a54b3d9d09b4748b1a432e216d4311891c717002ea2f5c81741ae3e0b40d16
                else
                  if c < 2 then
                    0x4b2c94324a0e02b7251520a3818a6819a072631630345925a88055a93e303ca805a5c10e1510b463e746888d5397f315d34a1e7482511f3e44e27b252d24888b1e84e5d59c950275add34fc63db9525c7576485da6fd9bb892442b377af14a4d889318b8cdbb89570b04ce830b70d02c86b179282b690504415387e4aa5420d0fbb76902d85b71f05196c158215d89a61518bf7c86b096272412a53ab1f6762eb15ec61567ac67a1a378a2d2f6e45978f21247aa49a1902d5d74a098b24b52226
                  else
                    0x487a9b6c1380344b2ccc7371e2ada0f9f877f4ca26130c31184f6933451cc832ce4fa640487197c96550ac5eb3a410ec435cdc9a7a250e558129a424b603b15229d230016e5abacab391d7203d5706c4bb7055285d198d94b0222a888a6bb5a9a8bc6712e175a64c289d2502ebe38257a42d6367055bd6bed98b994c85c02346d12bca45c34c95b4f757e340b64528e9339a2f4b1d3235404c94b2e0c1b3b14a1167266ac9029743410d4a63a18c2b1116e448cc97578b22715b715708969aad9
              else
                if c < 4 then
                  0x4209487c99fdd5eeebd6b060e21a022321a8862577f1e9086f2d7d11500709196c24d632d8305852a11166219a88428c05f01cbc32dd1aa021559121713c0326018c9581ac30b810ce3b5ced7916a192a25e49558e67890381a24b20d20d2550faec0ee2329f7579e6c183037c74aaeb169516425238896b670f96b8ecc204d300909e7468965c59b09c72c1499bd5a6ad0df1ebe5b2bd804536071ca888c06505cb9ec092a2699a4c9e8f3064359ac86f59381279f3d09221312a0baa41802a
                else
                  if c < 5 then
                    0xb136e9378914286212ac03900ca85855c14a748a423ad479f6d4563655300214a3ab9f4445cb65051d9f835048468f20a7141c7c174328ad6e7988d5ce25175f164c731825aa4a85ea831803deb288a850c84cc6021e1388ed2650bd6d383a4f06539342f044e6c1b0aa845e08ec6e5b56ac1905a1e00954bdeca4ca580a09794468b2a1cd180283899025a44a60ace789c79796425b94f6c4c49d0cda248ec335532ccd556298ad145d15e0846f0c80f198c8d6001824e6bd19e5abb8224530a
                  else
                    0x7d626ceb5252c2343075f4448985a825136b02ec56354a343ae643d24c3a5a40229a1d861911d9ebd8005c45e2f08e65c50b759471352c95570ac4934084980d107c854853990b700931ae903d787659a10e551a528cfaea8fc0da4746e387c093cb2b041df4a684c39a71d1a6782fc6aa5cbdc5f457133901b026f5d0d61a025b705168128e7e19a98eeaca48589270e8c3d1833f02f16827554f7632e9304831b77073c5f7efa619667de8258c0ba5320b24016adda056720bcc6f50b87c5a3
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0x5e0a013b3525a860d61c930edf829d4ead79c365282a969157432a979226b8a4774b1bb7821a68f14a11bb7d4b7b2dc4d43ca048204ea1b9782c3ad465c9b44a0c05f887268c7672a26a8d6f954d38a0400e094a4118c0c66557406d523801b11f86be68d174f1eb25247534e1d7cf1b6aaa0db823111cc16273f80795b368e69430c52e29a061c9c8c8028846700944015da59e5615254fe9dc8496c85008803319651d75935410553c2041abe70b473e39b3035dadb8f23001431b03377ec84
                else
                  0x9aadadb82542092c082212a50b333a38a973a182c5ab80f3c0f82095045edb28d507a098a43197e10e4e89368349ed12333d44dbf080cfca3ca0ea65f49bdf431411f629d2d9b8661861318ac152d45c15879bc0ab44035565c8b700cdfc35f0ac9d1ac54958cb29df92665b2025cab138a9d3b4e7cdc07a4e62928c9ca094cde3d07706409f2c15c6230ac656c57cbc1096825321d292d49c03a146f5e94146bf0d3155f34c67a44ede3225c3602c64f2f4e40570210776c35a75102f97446ac
              else
                if c < 3 then
                  0x88c8a3580d7939b82dbf5a555d24402a3d7a990c837680cc38c10dd16f85a9a6ece319f31c9344640054014cc9016a2467b49c27056402e936a30f64097492a927c048de689851dc96b4a010d009024e58dab3d64e68938f45cbe3774b2c764d5230a68cab4566f263ae8e5f9979ed378c58d24848dd4b68daab1aee8b691327115f3849b1b28048b181cab20724117672fc95ad2148683489a2331ddf7c485122a260495a56b1fc045eda9812e008a351dd2ca61c93a592d269793d8b95c70e
                else
                  if c < 4 then
                    0x43414437c12d8b80b91c4a1366bd10ee438b8f6360a67450f1d5de4a78746d4b09431e7285458c12e3ae6efa23f7c4dc29b622993713694156f645e169818a9f5274e433d2be726940248f9ca93982331a56e25c88c6114b2042dd6f78c0218d12132911590214c02e5c70a3224e5e161b824afa1281540141d3914fdd4d8a3e9dc1cd1d1c1cfe2b290b43270a6d65b3ad4415bd742420f4db4c632414fbb3609da3358825689e8a2d06fd82caef488aa694f923d00831220d35c595abaa96a9e
                  else
                    0x4c36d9eb2526c3ac240a17645a97881c881a669f59bb149b322d52512090539161c049be41c9a664882a96a23df5752db74f19e435ece42e8204c0c9f517e02aad03f6e11a474405b34bd0d02d34ca2d50600e45a31215732693842172e25109640d42d4ab8b14e635a84982b56aad26a41dd109eb96154ca2b0f6ceec2ba95a8ac22e8ea7af50735a86ca1744cd4cac05dc5490f549f7f25db606261085e2a632274e8d68c628813172a98aa9c29806ec09a185833050dc6dc4c902d68568a9b
            else
              if c < 2 then
                if c < 1 then
                  0x8629f9b670c480bd1e798b32443b64fe44b10c9905852dd971360094288085f395890d5c9d509681403a761a42b506d6b0995a249685c051506108744889318f152b3747c788a94a2a53891f196449b542af4d876312698a631025a4321ddbe7629a06116ce5850e96bce638e45301ae66b5a8b505ecb76932cc9a88675f92887cfbab9a915ab84c21e7608a3d05f0758b895f5f32bc8bef30115e6e0120a6ed1424b9bb9b8f4a3dbd662b67a66517374d18428e9c1e927e21238d6588b672521
                else
                  0x90ed202bc50bab22504973c4e13b8420a336c983dd4151946014e5357a2efcd1262e57ba31ac144d84d814555928af4c8454d6c3090d64a94e94728a17e61b2604b34af2ad9fa719d2d5e1ee04496df1104ea9c83ae5a8a681c51160b4544b6d175e56885608615fd17f7cbdfb6f9c222a124cb37726a7647d6a330a85505cf2536835e0590884033983183f1200c547ceaaa136f23dc56453ca0c2ce480f04e4b94fd64c70adba21d082870b182bc2630528804c092a2d40d20630b3e0009945
              else
                if c < 3 then
                  0x16c2c3eac38987655a29e336cdd74f4580258193858a48aa07a20c847e5112ba2194b74f484282cf4791b322b528780552176d54742785307b7eb1808315843e4c032555c19146e273775156051a9cb2e3671ca21271e3504fc62eb50912cbb7cc9886b53b759202299a0e14a857d9347afc2027e8e0db9182a0f54a24ce6c3e219b36a903b4c6c953b763176ceb03f246a59a32eab8956a6ac26a981b6ba81dd4bf1d72a692dc008676e9c5811b824c45f5c061a3ab8c8593e8026a5e044c90c
                else
                  0x2c9f03f9eaeb2d0470444677e051a62c49f8a3e220662c4ccb81638d3f7463c5a8a1b4505d25c2a523c842a61273c8ceb6aa60b1f40683022e2c28e9832dbdc03672c548ac0bb14675e1f699477ef5c258cd48cbb556ab74d6cdbd2f78f5c901af349912e081b517aa157df949f12fdd3c81ebd90aac3044ce6a54e46f92befc1b01e8c3da9af83cb58321d2666ef0286d04ba4ca68415889837b4b2c26b20a598bf7af358a945a01a854afb4406350a2079b7419bbc447841202c8dc0107045f
          else
            if b < 7 then
              if c < 1 then
                0x74a63239af998ab2c56233670f930064f21724d1c8b076ea68b7220d1cc50a29a4c4dd6ee43bb30c5b4d477ef2eb555cab6c5cb492c81f3c6522085c021689649cf907e8c7377845355c09dd4510ae7c37965e5c6281920447a65c811c945840500200182c3bc8de2e2006a369abdbbe05661c4a105e0c4a3e50a9d6623e7a08955a0b949dba10c87b260c35b910dce66501499c35c84830982d8eca74e593c28d3f4a9058ea64d9071122f08891494306faf97460ac7ac2a0e649ab9d3a4d8ac
              else
                if c < 2 then
                  0x8cb6e9f40a229d6ecddda3745fd53c1dddd814062e2e5290190055bc4356e14703e389b34914e8e9a80b5142cd336465e0371e3be6f35b3b301aab8465af238e32b36771d192580e63c5219c2f44b47c59a640330422034710cf22ad220ba1135aba84e619b06d5907a74013156d02492048aa4a416224acd4dba9f45b2e66724b252a304f681aa2759464c2825a7c6ae718b50cdea2746e263d220ef202b097a88a22f2054b83147f5a94b625252a957e0d166d2c38993d0a634ad98c5f3902b
                else
                  0x32dc588bac0517062aed82cd1db1037df51349d8c0a89dad9a162f9a0f4665e2029e0802d278d6491d551e3c150414cca1be90c524b1dc6056119b255003e084ec32d0af443c7f1b0546cade828890ce0ab1ae2dbc96f39ab444a01eb9a609ee5808b17c3a22035e2f4d2aed3915543d9d48c2e24bd0dd5a7e22568341c027157cc3b22a1c9166d07862f011a1740284ef11e0b84c29704591977b685295ac8629907d1c35d42021547e996504472a387135309558412f4005950e58900b04538
            else
              if b < 8 then
                if c < 1 then
                  0x5801b007810fd3a0d810160cc92c78c1a432a3afde340eecd7d1518672f5d877ef5f9a7375bcf7d6043e83252953d1ad92441028741706944a0d68680c82c8686533e5452fcebe4d19a8310f1aa00292dab16a818a28192aa5222fb045f0ebc5c2b63431db7241e09c674113394b930e45584a1b56a31f60847b12018e9e28cc6b6135ac8e3b36a3d9831e25882cba9b3642e012b8a9f2a84dbd8b79f2d2e4e21239017160a820a4322d2320acde408b0add0962d8d580458db7cbc7cbad7cca3
                else
                  0x8a56d227e7b05143125b6b89e4861675ea8182ed189af869a326cc038c7a99e7ac6f8929753b61eb868a167a3a6b95a94c33789cba854a1a01503439f0663f2a54b126029aae913c9a23d72f5a0c416564896f1bbab250768f4ea8a8cc38968e485734e1acf8304ed01d42cd58a669297c714dfaad4dbc6e66d1d848628845199a89cb1a96773643bb732c27b69e2d32eacb403c59bad1d5db29a106233a0e03963301cb9a700dca8ec659f90bdd2abc8af1452c22476688643224e1270259259
              else
                0x9d36e43a639e9f6a4533f101a8d35b34b55583c150614c599b77954c0718eb43af0e3c252a39c1e12353a7598c71912ecbc099bd508262ae16dea5a6172a91833d16019314a018d18332734c4040912c4329df1d2d2a6bd74dc1461e414b290b5ea26edad517d24906a2787b8bf7db95330e5d578f8050424e25e84e98a241248c26420882b8fa799a2d500a7a783822c22a5ba60cc9e00c6794868d9125481dc75381f3e8574121b4317253eee30d0044f37c0ca3e040f22a2400a85fbea0ea1
      else
        if a < 14 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x7c3d39d7a2a08dc11c207952cb2720faab628341351701eb9657e30b2ae18b0641e0a38ce831a58c2a324271c1b6181f5aac55e47282a3420c7dc9b505e7328564acc4531298971114d3ede3996b41e021a7b01b1946caf149212b16acf94b8ad6c26eba953885ae03353a92f83308b53a92f445aa59b47374526a8f302d8aa99233764b903c90707b40650f1edab540a5291682814da3d5ac1729261aaa81e59a9b59f8e5c79dbe8c408ad0046d4a6c62e023d7dc0d4b625a166a09c56e767a1
                    else
                      0x9a25d310cae1df1e761b97c5da269235e0215108175f6873039284522a458c44951f8c543e6b1803423c031a5129d5644a2e15b3721398b1b315e35531c5ce31660304ca0f8d64056ac6d39d822d093c7a60108f624c81d3132990051049e0cf4c22ac8a290a535899b281f0a3844c59392a34275181b484da55885312045a865bb5ef14415118ede6e52259200c0af401014f5b45f8d60381c140cd5958356b8d78465501729a44546df05875972300470542115fae92bdeb386713396cd5c58
                  else
                    if c < 3 then
                      0x2d1f045f2e52d7e6058d031ad392e95c0d4a64f275ee0254014833c829854f028d45c5941f2e555c7bb6d50d34ab48c0d8575d1d3624bb639749385a0e91f1b320961105110a86262e2338b962e3c29222899873470b2a2f269289cb001e733e2a12212ca43d6dc8fb752cdaa881ede564874a0a0d3a09459c2472420910774c95508dd00acced384125b0812e9914aad0c8d96f6620b4de1af112491d3ad8829289e2c60229fc1510043960b63b9a4acbd8436d74f8c1213e5af0fb04adda2f
                    else
                      0xa915cb904e0a106ceae4958b1f9c107241a7ebe6a3786829842d13385e659cabe56d482af21d45a3d2195404b47653d03e268af5a02e12d03641c4f4f11f405250b26805a1577b3ac4d74b288f1488c9b5919881528d892362de4f952095f066d45200c84a686d9fc4ba2ee952f5a7847b4444c1a3a6db60be180b322ac38cddacd407a84c9ac5fd4982c221a42ce2966b640c7202ec0a29c3568b1535a945c1c7530ce96784d88421559d5ba16615617e5be44f0959bd61ebc7426b5b1446858
                else
                  if c < 6 then
                    if c < 5 then
                      0x8f8181599460240f3e4da656dac7735d12341793d45ef1b3b5071d322264b4764b8eba62e1fd503092c704868c6750a4287c5438863061504ce6b44353688d636ed9e70b1ec1656d74e5932b53ab2e6bf724e1297634c168066b9202d171246e528f960dfd43a98ba8b55625e5551d3d6eda4419d31d1d3d284ad74e69818f6e98b245e0ae901459540e1d5b60cc70124a0b1921348dd0af9be0a9320607a6d005b2ee2ca4ea95dc12bc3845cf84c64a64ca83568c9c7e6d055908a20bb68248a
                    else
                      0x6582b38a70b951c34596348140e6ea4734be59a0e3568b8a5049b5838f4cb0370170822d43228528216b0a623da2562441f7a0228e1dcdd09327147af43021eae9d455556839f6eec85a65ccf3ab2d5f0b187a48b0d05a56eefbb58bec05c08dd36495edbcb0247139ee20c75cde95a62285df6090aa19efc2a4932969ca2af0062d7009baea892d8334745331185c2b2a4573a31a094cc46da5a35cc7746dfc140a08493b18d559a3e11b487d7b2256c42f5f354498e26ea69f05ed28c880ad
                  else
                    if c < 7 then
                      0xa66299b309ce077c859c634b4ba79f11e2288fcd42883dadf52d955d6e3c61d08b2e591d4a6c52859fb31046f3d3e40c1a715c6a79ae292e7a496c376da339585e6a692c8bd9725653618a8e497275c4404c40ab26dcb90bae53ca0a89187281208319414d8b6f09bd6b4425b9c5c822694e3372402f2b060dfb68ce9994793c83dad65b1a4c0a89596d82a3b0baf0fbc343b4808ea00ba6542cb5063a8322c2b4bc7d4439118bca6a468302a7e7b0609d0b98f4c8b0a881d220d497a06105a15
                    else
                      0xbaaafc70f340c38b4eaa434b6c8721029974568c2566d18bcbef4c974b7153763019461461b555eb1f5b7b7a20f18c993ea27dfdd22f2c982d4155f7f706db7b31f9e0295f0034c40c1a0f6f3309403ab1a52d223008c9f9409d2dbf04d38816c8841c98cc23354148b6ec13f977d8d92f1d5d96f09e0e316c4b382989274a59e3788d2f534020a47825dc18680ce143a1ef83a474844bf522a70b56a4ca47a7110891e843980f127461a04450272568d10a458faf2e0974c8e2e9ee59815ef33
              else
                if c < 3 then
                  if c < 1 then
                    0x465cd077c16b60064ce25a28635daac4d224922a0f0e249266e89521811c1c7136d4472e5e7453468246029e0c232a062daa599c6876b046a2fd9042739e5c704144d5cedd0328848818c9962377044b957020bcae7181e58642d6aa163d3536cfbb867a8075f4aec63915657a40ec07015d35b0f5114b9d2e0df4ea614fb02034670de1c8898135e5286b2123756bd777ce4836601465b2dd256556ac3722da17385ecab3d4283b225cd1e984115f04852b08b7d8857c586d192869b2ae358a4
                  else
                    if c < 2 then
                      0x150299d98dad2bb4ada9c72982b494da7c5b562ddb8f7cd5a0524c3eac00b27bf3083744f985b403302a304d0090c287b84f729164a8293ca82cd1303363c34f266b27569a183f7878832f5b14170623036c22490c910054e4e1ca42e8981574de1d0078f91753ea4f749c5c6304de36224075412fdc9d6058cbc8695136725c24c993a5095e5a5da68265440abc6b2a3103974ca1602922510c9cea23b5c85435bf75f017450848078245138e67a850144b86cc84aeaa86228aa22d0d5630da6
                    else
                      0xbd42437985400cbd1cb238f06edc7441dcfa71d4257728abd60bc7d0071dc0122c6018a05192c5080010ab28308b849abead45b9b196e4a33d3a4528e0ab3239740ab42627289e3aa4256463c08e18b10bd49e16ad0c2ae706c7d9542938c2e3ce8c39582606a2d5c1130e8236f38a26babca566170692974415f961259f4a6ed284f7829b96ac38fbaa295fa540c232146a36aa7a75b6a22b5392229438d05aba7b315155124e5a54c0e5e6cf8ddf188942702fd8b6405c44a7b351a01f0703b
                else
                  if c < 5 then
                    if c < 4 then
                      0x3352d165af6b416528547294071e352d9d69b6a3b92ed433318c624b66c4425a92c5262729e308d4503bb498abfad7419f7ed27563f4ea09ba9c5dc510a09724e909100bec82ae2704ab0cd48eaf019a476241dd4c026072ce24c6888290ba30272a7d00346a635943bcfd19a595c3240f01ea47530c9d1cc09a5c0797d29afc48008fd2da4e9264f64062810456b8026f46177aa5f1308655036e42f2cb81df9b6478b313e9a65794ee0c0496a18e811a4a766b59456d050499a30f995b21f45
                    else
                      0x86186418a5279d52b9d4d84bc9198d05e05bf4809b9e7eaa1ae545ac4ac66d2a6997a79f4a81e5570d0203514862b0561ea70179964402b2b089b078e4d3d0a6aced6395dd91986ac2f5760ba366b84bd80fdaa53644e9d231db554c1e4926281cd21ebd03a6274c3d8c8ea291d7034fba740c098b85840d3da84707d70551207ac9746e572d0658a1d2195394c06b8c06ad3f5b71b5611381a3b30519a5d120c5521dd83a950ecc8b2081298ddb04112271d0aec50c0d0a059a33d0505619591
                  else
                    if c < 6 then
                      0xbb61954783d181731098f86e090408ce9a18a66856ae085a9410a1b8a74c33876a95ae1c7e6aa38098d5b92d2aa77549c680ae5b94e65c1c4489393930702120dc749b2f17a400ec93a911e0b735791d8c034f07a34e0434a4e31c4a422dc8861f9e56700488f45f8172c2c1f1d3cf90503d18364747df3c726de44fcd2c11622a41eb9f9018d65257f649d99e35928ad0c24910def4daa105b0c13d41a9f0e45e80a989fa681d4d920e0d19b711925ac864339168022b51fc76a926c21ef98a4
                    else
                      0xb2a03c05d628939acdf888171cae7574185643e74208743b9b42b0440d3221c903493b1154f058aca52c9210bd5bf2e4ad1ce5ed4080210b0eee2e055202d2bb00806b6261503ccae8457616964445b8b1a3ed0b21012044ab1e9b9af25a72a8ab8b8e4c08086381c1670484ca2dc7dba6d0216982665222367cd52e9c08286d5402f3e082287d0adbe361272b40cb5a49c131762ab2dc0819325b45c828c3e1540609d59b8728d7a2fe0ae065e222a08534f0895ad980a89210d7cb932309504
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x627631f024145b7775ac66e8895a46645459688e990926c143a2eb8f06b905244f9d4055399465a229d1c049c4c3b6490132ed1ba383af47bd792c09ca0bb0b0ccbbc7740357c0fa92084686a207721316e750ce40655025f208145614dc2674835d4c786d19a22a8098008501b04a0e58e5484462d44905094d618c50b71a19d1d0b61e115360cb66e3d89d7ef2f484b34e83147e4bc8e9652f0b347dda8ec1596efdd44bb06a28aecaab56af65b5361984690e11c38c8062c5e3e7a53f08727
                  else
                    if c < 2 then
                      0x8e639abebe3d69afc5009e05adf5281ad600192e071126114d400aba46a40a4771c953f40fc79a6e10ea630ebe06e0e3e4e1e0bd322403d4492b608632faaad74bae6cd6393b55c22a8090f985e2e938888dd4c98c83032f1ccc18e61951808eda98f76c4858a8a29968aea77ce554996e540670eaf01602a83fba91a9cae713dc9f0cfc81ee284549214b3875149a3669ed6aa19f3d3056607a67ab260f807b406a94182a2803e4704cb70936cb3001222c16e69cb6c9865a3cb6bdd5e4c334
                    else
                      0x4a7a7d807700008cf5ed43e0e5a82704eba589518a8a0cab642120557a42ed44f3db502401c3468825b27b39b138a385ae72a99b643251d84b79e394a1ceabb0022cb2b5670558b420fb8da02e9a6459bba9252e8adcfc6264995010d63dd9ca44c3945a0372f70caa8c2ead37d4ab17701c9bd043a5ce727189ea97c848983d03124295952509b2d7ce968da8481203456f2ea759ccc862d4bf23254b03ac1f4270d2ed97f0d6b6b15479e48e150f7a049173c7045b55083db44d65349c8e3ac
                else
                  if c < 4 then
                    0x1e88039001da10bb08ddd437055f3d4288d113cf5c3231f94604705457349953a41a18674a78b4d0d1b5131ef880eb581488043ac5cf6e1e7ae84cb4a9281d08bc4dc683c68470deaba302e3cc2d3549f00a27b5bc8e10066f2bbda2b55399170ec0174090477618a33e9860050c9ad006d1bc844f5fd14715090a07c83ba2b4e36222aa30597efc7a68efda6864e10656db42197d10b8d70c5f54cc1d9155d84b7285358747c0299430a806f48db46771fd766405db3e4db29a079e23443d0d9
                  else
                    if c < 5 then
                      0x4afaea9674d8ba21041a492b539b5e6e43f22e01a6991451436069c47a25151198303c167e59430a828eacba55a54ec6d7043eb9176754b97712cbbace081380c44904f6c85b54f98a5a6a54bbb48c23b386e7ae22091478815f3da7361a534c0e4a121a68d9c3172b6aa17070ca08b54c39a9f1b68cdf9cfc5b116b2bba88ddb28226e8916ace2da21496510b59bc3accd0914356f856a41d8eab565c02c518cb4c0428a080afb0960d204960158fa0770211f75533933a31d7a3cd1bab0a3dc
                    else
                      0x90dd99f16f8cc24484b43654e5525a090456f59da718ac314745c5217a2954b4320c9d75365139b1815146e200750044dab374c5342f40286d255cba4f8922c02552694f6c198b5d4b2486c3a840a273ab10ccbb3969cc47540184bc4d104754a8197729d0f7cf44452d4d4ba5036088bab552f1b812a9b0baf3a80a0c1c068ec52789e8b12e29784194a1b92ee4fb0870a024b2a0cbf7e52a59175c6541c3ec361a9433232a509eaa75b83400a5df9138bb88a9ac9e3ef64888adc8c5302a34b
              else
                if c < 2 then
                  if c < 1 then
                    0xb81291860a2e0a390a1bdb0021344365b494168ca84956c87bb59da926c02ce15214a8c0342417a69f286e2c5953e34a1b56984b851364a3970a834989455d7159ba2b6bc232ab429ab5f728dd02513098d56f308ab8bdc38955d7b36af3818c9aac56c152b2d56951854a14d3ec66d6685160e9f07032b17840a9a4b0430f75211900851d6e39395466a539737e0af537931c8efec4c1c095532e6d092715c8c348ecc2bac58edc1a54d4d3b15d53bcc00a148e97082c9929e931193d66e594f
                  else
                    0x6ea0dd20c0a9c86af248ca2ecd271cbefcebc3033c544c297ab5612a8574381ac66128432415d6a61ac1aaa911e327853e897935634387c427722a5766e91c8eb25b3ad1c4d546a4c58a93cd50098014f45023a600de92b7afcf9670dddc0501ca358218980ac2a6b780f61d58b6062a96d63cfbada8ab0829f853ed8fae2f3db07ae15e8728928532c402c04e8a90c9c3a6bc272a7a624402ab0f0c39c1482c9f96f233a48462092c2af168a3d14076768d3acede893461d291ef1681aa14923
                else
                  if c < 3 then
                    0x964408e40f4a57a2ed533bceddc8028668fc0514ca3abf010c0913a8a628545c0b80378e1d3b1ab78ac5ace098a68540ae4aa998646b4060037dbbf3c8551faa0cfab126e782b0a87c64cf103c4d516b48b18bb481142af8272ea5072532e369c287b8cdcbc1f357d284a2d8c9e889903b20408bc95e38bac0d3706d6582ba9c634a976b56bb7da5b763aec68b550170e7c94802aac4a883455994c5c377ebdcbf6cfa5a100a0b039cc9e5b76f15029d359370569a9683021b76d24c2ea911448
                  else
                    if c < 4 then
                      0x5cda240748aa294164d0ebec0499433c944aab433f4c64bb3995113b663ad51183e03f3729a86a44a88e410cea5929848b091225e70eb0479b31437c16914b78d985e26dc7e092f94114d6cb5025111d984d1416b126c896acae0865648ad9aa274988aae092c5cb2e707e2b58106894b68ea051a99d4744660302af01de643172c6d16c517b758d4aa7612930584603ecdd37984993797095d4313a4bf6b129987ee65b2913c31b237cccc3c4c1af4f1af539490d592879f2fa07ac24892969b
                    else
                      0x326edc3310ad214cd503a342ab369375baf988604682bde022c70929a92185d9f5c02d72a5f466741f5a6ca5cd34834a8d2085e542499394300e7513d693a3b21e6be589decf760888a9f64ae0540442734223493ac9d1078c4a9190e29a97689c5b332994ba044a8b706d00a4f5af554a2dc3023553cc4ae4ebe275d3ca3e9e6357d46e9696fabb55c422286c50fa31422db39c3a08f6f328a1123a6295c6a492351c10dbe9e103752120f3481116723503968ec80d5910630752d91a289cd5a
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x8f29a91647dc8cbaa13095e8492b8c8972f401471e4111cc06284a4f69657848289b186ad945e7f7abc58464d09014c0c3917ab81a81a2948084b522505f360b2a5cc2356cc4b45aec00b657937308298897511910ccd8d529e0409884c0806bc9a90051036aafc1166e0e0bc44b453456f9f349ead5cead36a355f4e0335d7d33b0d053b888182dc4e41ec62050fb8b716e870d5542a58fe952150c124486c54e0b1ea3c48c88da40d853c30b9c9498c203826f82cc54ab01e5035f8e8f50b40
                  else
                    0x128cbda0f2cc073426d41646c8950cc64b3a07e354a5199a37c6431737005a7226248164182d478382024c8a313984ec89712db38c17cdba6a15844962812782c0f8e52b939b30003d701188db2252b529e581059b3d2873d39e1428d950e7d0c7c02a729040308e4a9eb21053ae2d95283eab0c084a8189780d252cd815bcad6c0783a3d075559b3260e30e6e22a18745dea1422562582265cdbd5208f4e9ae4cb8940b47e82383571ca8267061085b78082783854b554df4e92acd06004a1b6
                else
                  if c < 3 then
                    0x71761a3a92985a5302559c0658d828d2a86828a3987270c3436d2faa8e8d1885e9ebd55c88e53428e98b24e13c9892d939572650f9f156dc70b6d166468eae94dea1e40d4da96310800941e62569751369b0168a2ad86aa0431d22aa691332d59b8b1230d2d36d23ae1d5a6447c719ac22ee4597316aad30e1f215b6801a7e0d2d6a4097995d3eb3326a903902204d69332e489e8c2b920d16a02056a4038828ac00a0eae3f80c42744e41da7419bf017a70baad475d962c806b00275aa0e8450
                  else
                    0x48d1da302306cb5cdea570cf8e553336ab5060c253b2aec9c58088afb534400796423628a9b94014e2da9a207c828e5020245e630640a9ca6959fd922f9a8458a4b11b964fd30c95992840a79c5f3978c642e9192ae5d89c0d9da74d45c9074dce2d6ec8bd8953c8b96b7431b26dedb8533999c3b6472144d874e0f442b824dabac336a5d1bab960c2cb50a056348058c191071c8e1462c2aa8d7e185ad437072dad707d60486cc1530ec1b0afd35966e650e5652fda8a2ac1b39603223c4af96
              else
                if c < 1 then
                  0x6a69221a17e1bcbb155208485ebf226ac9b82b9f6088f1ddb465ab3598ceb938b588458722bc89a91ca60f7649a7ebd91676a3040142c5815b3ef4162c17c3766070fa7547d850d1a0480718ae44b59b663423a3b94968624acf4f92710bc882a8828a796255cfc13f58025d4935054c9061d9f541eb8680fd70d9870b477262821920eb0c2cd9836b896ab23530fd89a554c3752411c74c9eda6c3da3320d6217948c290837834028c9a965c98c4856519180ee2aa4340c0476d187bb4761d11
                else
                  if c < 2 then
                    0x84c42974c7a0416b7a19d7cb8226608589cc08e03c7cd25aab21a7bd9666b5daf69455741164b0131c5bbf78535b6ec11b2ce4e599411caac092ddb315248d3558bd480baf033855c8dab5aba2115ef17111283e861a1359045cc026ac0ae5109ac1786c54160389e0862903f10adc13266253c6b66f0d52602cc9cc50410b46ac1297e5b962699276171aa8729844201450262ec0a412618e18c0d1ed2a6eed02003c7127e0addc7135c123651fdf80a2f901f793c3a47e7a484eaf045d5858c
                  else
                    0x410f04f9d2679fb41e30f48d27045335928a641b1c056a2417d21fc1a890c153ea9b0d11359b98f027ca54ed2b21f20f394959f44285e54918e588248c5db104ed70e56652dcbd6985c2669a42b12705caa051553eba65a50a46c57115e862ab2b84776a8c2b2edc3e73060121f497dc8d4a6b818d848e4f04f97250add1bf0044e4c04cde08ba313358078ba286f86724e2c4642564842be9b824be7867f5701b82d4c08b6e97ce253c4da0c917a9652a4b7a00644296a689a690a8d158e8b07
            else
              if b < 7 then
                if c < 1 then
                  0xb33170d2c14313a168ac92a104bb6838e1f7ee9b49bcc8909b6ea348c0f20254ce2c99884cc857b187423f62e068aa4bb78f5cab09f62cd1263445460eee435ad504aa651f1db2c09afb13a90c3ebc04476a622206dec423215a9f5ce8b361020f3e822c097ad6e19e04cef571d32b8854a0f51536d52f914983d39145c14144d1db28c8ad5302a50c110fd0a29650b0562f0530f692987591839e8538878e6b3220d2859a1787c96cc56aa55049ab12893b192212bb981ce1da921e087ed144b
                else
                  0x48e52b74825a9e1cb19213e9ccc5895c92b0d16857be6cda959040b321402b9c005a01375e6c04c09fa763151237c105a25076c166b11cdc74f52a600029a6090d988a21c3540aa640506f5fb1b6e4c984b091ad9a65f3e273e19054a679ea21c71e3ea61a7a4e94b0970a921115c360441d0b7b765ea1167f02544ca65696dde51492ab5a62a40103eee24a7f8023352215cd55485ba141aaab0e0c6a75a067be2d1869e513032baeccecfbc34c2260eee9b055acac0581e1e4ac6aa778198a8
              else
                0x7930453a6cac1141758a0bf72baa9d6d55e34b9a4f5055e4e3f11cd3a6ed10502da598a6bc122b66e8442d56553af82c1f96390b0bce56c482257166d80190141da90ba5d6da2b597915ac6fb6ae35b5f98f100640da1b6b4fc636b4743150b6048f20f29944e71b192962d5612d9609a1697031e6215d1f1ac5514f6c0436241a09c4471a421c785393828e81381b76974aba9b349d3c0c1f5d0752a47362eea99b5ea9783789b32e953da15166120c3d3555b2845c4000bbe522658e350054e
        else
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0xa5750119246b3d314a05c76ae000189615b9a1cd54a2d91d368b5f518e10d04500dc415c263cf0829bc890d62b61965eb6097d89d3ac17aaa0e9720baddc04723588fa61d4038a0d49fa60e3a2b86ce30a484e445c9cc0060b20457cceb3742fe6c1b89dfddbf4c99d8070fde268583135803544819da322206174b04a3c36f9b369ac00af4ae27170f4e01c2a8a058af2dead0c38d2b2315d85b4ee51f32956da226964370add881eee42ba3015a29cdce3d58e5ea925090c076b24881129553
                else
                  if c < 2 then
                    0x320305a2b6a9257571bc4888d7892b321d058797a4bb50ba4601da91b2e06372b6d9c1c13613e99459c60c3443c8040d4121770452ea894a2c103528d0ec2c44d8dc17ca4687bd3ad006324c879c7e6472602f91a2dd4133e5d50b6096704497970a4b4ac413f7c991070964d04aada2a0c0052414d52b58c55c176e4eb55c85dd698da780a24ac0b16405dea24cba9b6d0ee04235f822ee1fd690bd495ae89fbb4c2e3b667594be78485bb58adaa5aea5c353a246972ef4e889752784461efa7
                  else
                    0xbf687c742cc95c4622516383523457706576ed4bde663e195bc4549586b268e500d200496c43461620ab9888d279cf6bc566892d7553e829617ed99210202ab555e3b72ce459a279d344a4e8266d54de05e0edd54875ac29cb1b1f5e12098847e73dbd024c3553c8aa4aeae9c1f265a32310b4364f695c5ca90165b5193e9d7e44c90723be9f0ca8e40c5cd349247196375280c025bb600c198bb276fa448cefcda0396d2b5667be4b4c94082e2b888055fa240f0087365cd80c068a84949ca2e
              else
                if c < 5 then
                  if c < 4 then
                    0x130e320ab7d25d3b0534c82b16d7af56200b5723547eb5592593a643beae8ae975e1ae1265428089a689382f0150e71dc5564c65a86b6406b4eac100049a875442c53a0a53bc0a9878f7d414d12848ac10c5698f5650cab3804a5e668e70a6c7d9cd8b02242245d6063479381befd98904e514f6a243cb50742a71471055925e9853e522386d2464fb8e1b5270a2caf8ca2f18137c6bc76c5a53b418654749441e12a21959adec3fb080f28720e9c835296c3a534f0cae52445522179a737c99d
                  else
                    0x86560545d71445af25131582ccab32e498e20f5fe07d1d880497df0c9d147b850d40b5228e4c786190ac58dc7508f0d6b47a2db271d4f04489725da357d2c711640bb14844ad963e6210d08b2f55762974cada033164a8146d19a45f58e4ec0bdcb850084d36c1455da0728a55c4cc593d55c8c00a942400c412e085a0a0bf2ce86a4055b425824ad4c886b230ad290032003248e6c446d56e182f42f478f4d531ad02e0d84d07ce7151ee05adcede9cad6d8331a15504ce4175c7a20c930c1c2
                else
                  if c < 6 then
                    0x60d23c7754c3dc456804c36e2ac4af22285820d55298d8b17337884374fac2208aa8557c994a7407d8a194eda8484168b81f80dd260c222212a865d000eebdbf4c74eaa887a90b75c537449bd3a81dec7ab5ccdbba2eeb15c858d16b6053c3a26e988380a9f09308449058c142372c99885613c5154f5a4970a5280f8ba2350ae8e2e3e1c906fdfd058089ca23780c1689522abaf13a4254eb9016c4f213ef559eacac5a7336091162bd2233d58450323ea4a534c217751c9328cc5fa024e095f
                  else
                    0x7a4eb2903410c4baf80089066cb563588d9672421bb464ecb1f79fbc7880c30910221074a62a62a28d000b4d62a117ce49a46d91d2cee2bba104734b938a862f21e3042c4d0e49714521109c82a400eca254deca849c39b754d8b2bad23575ea22072379f50535cbda370169480f058f9ed061f46252db02e195e365df039aca39994e670ba5395239c4503c6a9538a1756a42ae9c2cda464d9d3032f28263080a30da1b22e82395867d1444e3e9360c6d6d07e9cc1b1c62ade8c414323ac4f87
            else
              if b < 2 then
                if c < 3 then
                  if c < 1 then
                    0x7e5c8c872c41b9741cdc81e00a8e70520483f58947751933e87296475c4ebcb72cd6344b01c5a82a4e4d8acef095c18854a1824ca4c607a29b6e62c4a48f219e6c4bd54e56ab374dd46109298a269858484511cdb8c233d521eb9096fa894bd6ddd594f42818c90f207cdde54144043f58ed7843aaadacb95af5c13282c0a234f5432267d61cc6f0e6285c11993af1402f41494946eb0757a48c396ee36b466b1c762adbca88cf24773d148a62e1a6244d004004c0dc394cf816239a036c70800
                  else
                    if c < 2 then
                      0x3ae6dcc457983c3eb11ab6b4671e9e7c1a7660a204960ec3906b0f935e60958bb82c470d0a72b947deb17924f18013d7d75f1c785881eb368ad624ba53dd4e12b9f8a5cf84563b14a887a36dca1e58eb60a754a44a79c9a0afa19b68542d323557ca6364d5739141312d6508bbcf43298a6981a9b42d17aa24d577e407ce4c9a6d65b2263c2e7a60a5851b806a45f1e7d76cdb347e4afbb561d958ad53aba9e0afa20ce853281035142a9ac60780884c2ab8d46999068ee01d49031bc7a0c552d
                    else
                      0x87501ccb2f2e0952317982f4c7827c6ced247462ac46cce8a2f02a9450d01c75082d5b708db2702fde5c297e50a1639c1708000d37318c379f1e80e1d6612d0f461245f780cd82e56089f6cdd7a2361205b8098b486eaa33a412de9d3c1dd96a8e9290f673286e5b089cb1b190c58ca2baf9186862af2b88041369d028d358029121869d4a3c4474e0299d3d712a6192b46d585a7c63c4a48aad9d2e60fa940dd9869848863767091d69eb063604de8e18f9d5e6ea50a73d48ac04aa034f049d5
                else
                  if c < 4 then
                    0x6489acb76fe7d6aa41eca324e23337797829ca5fc95f7e92030bc133bc7eb0d6c229d3a408604184572e572485b54f9ed9ba58bb04f069209b1160f9004d9b312c9d5be76b80b05198c02bcac54a31f987c6c022b8f8ac614e0fcc70146a478a0c3c8f5205052aa1019afd1a7148a63f3c2075c010eb07063014a860a22bbb59b0f182a74576a4513bee2e8306f5d3e90f5227b6e08080821e091b0483b0e3d7084ad1b9471153aa742d69d182dc084439b218b0498f04dc8418d6cbb94ca279d
                  else
                    if c < 5 then
                      0x9411104ab5db51bb262481f28943a4dca2fa90e232156d78aa4e9e842caec3a46a5d823b0612e220d43a648222aa67852c063ced28cf4a0ea03e6bd81388be0518eb87498421504ad86ba580c043124c95e9232257751c40a5e83caa9692b237538c26f120f8af84208621b545cfa410207284dc034453495f008bc8e70f6e627aa5d698ab903053f8f71c877f057996d54ea9548983d9eb9fa12a2235a854d6565e08f2b44d514468ba3a74c862232256a49a04881e57412d06cf98dbb448620
                    else
                      0xac7e83bb94dd395e493545a213b726480bd4aaa78c900c02ebcb41c56856f31bf6e94d6f48386aef67816b312c2688ad8e58a3020880080b92ea8342b5d54f62ae8c7a4d511b7460e8c447260e4c18da25164c2bb87483ab6fd75708b27cf6d40619bb40d2a3e48c9e3d4954d64fd7223f301bf3d6dfaa1924b8b6431b5142bdb172270821a76c0db7c914d6b6995943410d1918aee5644c05146f09918676a3bdba1081cb02925e5b80107b13265c44d088d6225142c01255812f653d007d586
              else
                if c < 2 then
                  if c < 1 then
                    0x4c128deb67a50b1cdd43a3b29bd55802e9154de408961580c107e82442805145f2c397813acdc16e8385385e3d774fe6608162c432f2c22a0f06ac48cde9aa2f5439a5b682ab363cc0f210c5a17e759049065b0c586651290c2a9560b5b2b8d55bbe5894d374525789768e2b98c7a6a2b70580aa926f511ebae0896c4088104c28d70e8bba36f41d67e1091d9e19097785a948608949f06ad85a32d675a578268c02e9930a43efa26d25b4c56a0d9b6d791db5c91eb902723300a59d006774ab0
                  else
                    0x1f418171ee58132cd17bd14b0406b128707b2f94c6488cad33c521a06ca403d580c0513afafd6a511f2f9e8d1bfb01005c0b451069abab10214d24f9e486dfbad1098686d1893f417c778c415cb405e3a9e7460489529a16b5c7b19709499594d61abf5483f2d7264d4cdda47a8519a5b472ad222aa88b3f2e6d4390da222c2af871cfc5e01a1e6c58eccf0598f28139120e5abf5db888f02e5cb141f8e7c596374901cc17a8e43ea88979132bcc5c64705409b3add832edf9ba201e59a4c6c28
                else
                  if c < 3 then
                    0xbf2500a791db37b27caa0b878dd53c8a328157d898a10a781a4b28957051fdd6c7edc422f4803014c753b494d413aa09aa691c7afb1468c9acc2e45604dadc4a516538762d03432668d116a7c804a69c4050210108c163a3d602a32778c044e02f60b1295de7527016ab0501e924da8342b498b406e1a73b1940b5a185c5205cb947f0eba7b61e0037338c8e1610c8d28e6543b70e98e7d14949a46e5ae36c1d91a24d1548c6959052e9b9922f9ba904829129f766cbb15901c11784229c26a02
                  else
                    if c < 4 then
                      0xaa84811774493d9f7225fba6483c56194a0306640968b5980ac76010a5184b79f48d06507e6a10324d008d4e03396ea21a6b00a5db0327cd82d471f4cbdb3db146d23416d786728c4bb7180759acd0a25b4ae79e7d1e431ac049894322d14056251b0e7499d2c9d382ad0150f036a09d72ca6aa8766f8d080e78e20e9a080c8565c1b71c2a38f51c75a4cb4b78c5f3e927a11976bc755b22eb22a9659aca56aa253c516110f5850142c858a989178c909ab4a1319bda7ae18063909e239506199
                    else
                      0x5d69309264505268a6e00941d688674272361795a4bb798c43781dc2034edbba4e1c8d43504179300b3b64056d81a250ab821d49ea556659babd73b2e446c5966af8e38f922a34e82af3065352012d11a0d043c34c35b352a4c8c87a7e78c86596da14ceab32d29d58a656200141e59a2264918235590f4e4d741324a2dd593de4f500d4b6370efa43d28a2780243b4b81840e974868a2b6a4932c61240c1721b736d5cbd913069f4d3e7414a6d7b8664ce853040f5d2576f2388e4b96700d8cd
          else
            if b < 5 then
              if b < 4 then
                if c < 2 then
                  if c < 1 then
                    0xa8fec414d72ebe40cf0107ed88877b2aeca50e242f1f6e4b45d114050e151ae0030d41a0c6ea3b3122ce7b20db2833635d9cec5d207704a00556cae2d1cebb92e9d8f742c111876cb2a5541c0c580214290f2bbda8f61bf92e1dc75d00939262d5385c991c73a36bc552253b52462acd82322be59325c06e12b5e7456c8c082e85b9a12ad4301a43a5c149bb0338251193d88782a66a344718ca40b16993b4940cb65e0d98a6264368a2f82589d0522c85e17b0a112a581ee88186c1a2a95abad
                  else
                    0x50dca0f4c79fa52e9eb0c5cdd4ad8cb265d0cac2869672c9e9aa054d2689b07536db0d90fa196144ab2680fc6ca6b387373332edf91658a634a689926d62d5267d64b590ad3e215a3581d16a319001d95aa61a835d2ecaf88ce881015af907405a094946154acb95b57d7e1b8317112084e140244d95d00950b39592c13f457d4c236a202f60f982068a48255f406d7511653eb13d4c080426df8ebeecf20212283c5e01a1a503530741e8f2e2e925727172eb556291290114672b98c5b225a1e
                else
                  if c < 3 then
                    0x450a8c358018a16f2de838354231860e9957838f24b904c4c6ed889e197c5c05679a18609598f1a714d7357e7b60940c1e2c5d7a03a8511a2159bca21704b02a3a52f4981c5b64b1218775cd5c580e3b66029e9b74f9cc490d05d68a69d2c744c69e82e810f130c993193e2cb886e7477f644d50aa20aa9c04b9f7c6dfc57705e380c09c091206f9721465bc383201a5c191ca60b470d5d71cb552fe342663e71744aee8899304beb27c707095521f0c5e7a3a35d8c48742fc18438792a138d35
                  else
                    0x4b68623681d9178508f3f723e3040a3cd2b6056f17266a52b4876130017d41f44c14888175628a49d48f02f0c2b18622c509711a474947573d7a2ac69622a75e3249c5e5acdea2c5eba2814a172f5558934053ba185ef2c0c801bc658043151390536970ed14098f3dbc0d38a42b24b6642dccf5a32886029e2971554d8a0b7518654ad73f336265cbe70f4db147031036549e4402ea74e0a53c765d8ae62347c49a224a736649c652cd1b69d6a31822809cc1f81a1a240983368ba0b992c1b21
              else
                if c < 1 then
                  0xb53611f025625e1346b132a40cbbb344fb5a251d007904a57147c69d07406165466b8f7a623a9be744852adecd716b4b224e54cb3889c1c1b8e1f3c9134b977c0c79f8f50d3c6a04d1f7ec25bd38294a11e2a8251ebd655b45d224572675b8a61e8066d66ac137c95972c1b536516236551e9985d00b16731512a50dca093a5018b825cc27a8356387a8ad4b143481097651df722271c837801b072d324386c74a681ac192f5c08d773e80334c59d350ed3b6b50abac312ed0e26a611e6c68655
                else
                  if c < 2 then
                    0x52e850b6880eb34acd89d924d454657053686d80aa3f7aa5b78520d2923071a9858bcf1e0a03ab0b282431185331f0042e0576b877d69f25bc9269a9848e82a2f2d4a80d414c262d32c586c625aae50049cc1e976500ca01129cd1a85ccbb87169a24a64dbc62f51ada552a1a7531533b2f4cc47c78b1f2432a058ad194b7450c5e54486bda01c3ba8ce56b2815e221a09a4d15ca6c9a3486da76440902a1294c45e557514c799ad21399b893258049e5222f7b598b3b2d209f2258b8116e874f
                  else
                    0x5eb92978a7eb4841255131876f084d584b5753e5a88d1c79f73426d9b24ddb6bc04585aa7ae0041510ba5b3a015424695fa645c8c1871e0f128cc2f2635b5418e1127795dcdc7732430976c4386702245091562a436cdb54ad45815610a1a477e09e7ee038a247b0260870b392a7220a466ad081ac81313009835809c91d3758045a216e52a2047987f00c5914768107d49018644dc18ae66635ba82d3a5a6612610f26a33e8288256020be62a8046a43df1d4704edba4ec6cc68cac393eba5d5
            else
              if b < 6 then
                if c < 1 then
                  0xbf55e9a774548a24b9ed4873a34b905ed52610a44c3765b8a3a4303c3e71ec74165619ab76da26e08a1b44620c3b49aaca0975d9f8342591118182ca67518c2818ea958c5f122e4578c9972ee04ebe65e88eac419a6df13a85e21bb6a5da25d14f170ca940e2704d326f586983f6d7adb5500d85a581d4b980c4c51265d44eaef49392acbba45550c4ea26099a1561fbe092501439ea9a83074718e22174b51dcfaa7c35d4c9511b66c952936b0c058eb6bbb90304c1453d4868c7654800f0660
                else
                  0x1619b239a3ea563e5c3936a15bc14550158492e782435168254c5539360e107727094fa662b54730afd78ad6dc0a49d4a45eb4898600583d6569fce6065c281e29cb942745b65732098631d24812947121755414355931e64ee3cfb924f19645c05d0e7c3c8a055240a17a90a8b1034da6319a2409ec4d682c79c54d113f8f6a9e00319744883deb35058a0c84c194d7e026a958b5d3c7f12fab3c5940c5d70ac47a2672e603a7a78c2dea58294c998422e419041ec975564df92e4f5b4568134
              else
                0x574419e0375752b89825158226076cb5a4aa6d170c001d13a970570e157a65db61c25e2e90585641c934bf6812f6c5c9d752d621d4f7a080bab4d940cb6ab75a58083292dcdb7d21a9248da8a79f26e5a089c4399c60d3a05684cc3601cb06f1a251257dbcabaaca9e972c33a5470c22330ca526f72ddca66d1b784a608ebb11f411b6a193768e892a450f2b8750849af54dd84cbd9332b4c8bcc0d25460e9a954bf793cc7a701440a12702062de13acd9a4b053e59e2169ea890b17977a68d50
  else
    if a < 18 then
      if a < 16 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0x781818284895a1411e0553c79c4c2a0a41b712490c0d3a34d02f01d68d6cd5755769335c328802b7668904717b80a6e0530c70921b68dc60a539cbd7aa81d132542911844b181f1abd2bb4aa309c3c724b0b03df008d55d1b2e7d63e92ca0860ee174ce892fb565a0d0d4ab206b7c7d2ac30bad8c6444990e8d57a8a6e2940f0dbc968430d2c25c41483162e4ac00bd1f2a421b650da844bcf01a61e0a88ea9b3385324376b05b3cb8c83b3a8e6ad18e2a5905636b0a6d3e2282112b321a3a94e
              else
                if c < 2 then
                  0x7374e390cf231c1124c490371b038046cc07564696848658c492805eacad1de0f5455e2289eb9bc5e55b7eeda5e1241fa2c0c451a5d498a50876bc34690614870264faa01e4302fc88692220a47b241a18ee1fc3b67dc9bb232a11b6a8dd32b5088a62d1fd49f6d61ab0ecc53938130794220239cb4d9c042abaa6679da24499c990499a378e7a61c7011b5a5f570161d7241a889585616104b5b92aa317306f0ca02e24e5ad97d13cf6f81493532da0add1f74bd3bbbd0c31831227a72e3eccf
                else
                  0x6c4a49a369931a46c813546c5d9666953177a9e6aca6a17d065162586440d0c057e35e4e94cac9f5270d728ad0c582c6cc086184010163932e84a60b16cda7894a6417f6939da8ad3d89a956576725bb0400c6a100326151b7ec5aacba083b454e09757a4931c8af901571247b4a810c60c9d1fbad6744b26c4b10e6c5598a1dea510ed2bc5c1e038683dd844320cc06e7e23ba2d6c19b6b451c9ae2fd64549c4eb1648cf3a4cecc2b70d9c80cca3c227a64c72b432e8712cdca640989a31603b
            else
              if c < 4 then
                0x730d9bec1829238549a9b7f73054847a6109adc3b5a63ad2f145d7292edd7ad6b3ed5ab2baa516eb2ea80404fc4b2ce437bd7ac54a06ac53be15ad53eec81414e50011e50f4c0a35886beb271b1e9a5abad718c93499d60a96a9c8613d48946b53b919665438a51baa8734c1538f01ce7e7d34720505c950869805a35cda7a502aaaeba65b2b11360532ee16a45d30714fde483f0ee30b20e69c18659064d00e577878b139b0612490d15c6947cf0c0a9adc4bb214c4490a981091d5de1945ee0
              else
                if c < 5 then
                  0x846c9022679a10ba181555071f9b9b04c18bafb037a4d02c05d0d49fb6690a70d628deb974ecb9b6ec811159bbb234c4cb88ae25ea67ca8e995d1cd936db90082c0aea1189206acc3d396518004c38014090dd191a32911024cf8dac71e493cb11a37c22428951593a21818d19e3e101aa719a8aed9a46a4a81529b445bf9c6aa2d6abe50752356403b76fd0b064fa82370730acd473a5741ea2a8e215812c115846863823039b18a51e55d7cbadb578bda96c0e51d35244cab6a91a326228258
                else
                  0x9e704c694e0b16035d219875f0437f2e1bc9220b5ca6d6b59485263764d4d08735904f2050e85baee5dd7b31984635c7511640b3a0a619524949e57408438b86f195dbac129b484d0d0342c9178f69117aee825498c6d863c0d6907600a967771acb570dd8396bdb2c2709c07561084c6af592e9421ead3e86f1953312dcbc1e3abb850538be51f1888c5b229838221a28de211500326a818e8e4a36aa80d7edce6c1473fb11db29bed183274893211ad60af3a9861e096e5d3b4a6c33a094d4d
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0x5ca480ab262eb65ecf05c5a08c3b3862b4010f1c82a698f0d68aee19270138b4b45b0c0c91fd985042963ea2d5a44ea80f5cf5f4c384ca5c6ccd6891005c19b0d8d26387d49f44b205b555143a5b6c32c45499a212063001cd44a2c1664ca25655937752c225310710380165db6250986b2939530864896a5d7353c113c88c453abaf6cec91a72a598b11a957715e9604800b48d18c162f02907556115bbd74e3d267e94972ba1df2f010341b341275cbcc9a1275e30a6603b3b770abe88c95dc
                else
                  0x415ebc818763592cb5fb12e55183c0a66c73af8f547f006328c5c628a41ddd3670828484ef04b6ab068a7892284005911590e06331f6dd8602059da3f28f13149dadc16b1591665c243081d52975565bc72dd98b9148c993f362be6e6d7589b3ed39283dabe29748b9a56c75e21809a2ba823407d229c1a614bce96e4b9b61411436d04ed33802485bb52b9d909aca64285ba4672a05f10f60a8723cf248725481b4ff02f86321c94c1dac066a65b396ec68f2926723a084b0d260ded196a28e0
              else
                if c < 3 then
                  0xbcd95ac3846983675410b5e5c9898a88ebc7a302b4aec88a2231261c66e05270871faa038268d8b4a24836b403604ed19a1649a8abd21f0249387d84e396a65e9c382153ca8dbf3941318e96cd190e2be3845dbe7524a2c897108f8925217a45eba48d02d849e682b72e5a2351a59713821c730163a0bd3b04cc65cf5798073e9c0a83a8387c3d4044e19655a76c9d10c3e642277ef5b9a02f0d7500cdc743ec98031649594852bc34ce134bb099171c7102896d70011cb020594b5e4e4aad2b5
                else
                  if c < 4 then
                    0x5ea4a985e4214b60e67af2141e35649a8b160eb003903e14e206400b3d32d96a63eca0543289c3a2d4cc024208952261a1649c49c90d24577886daf9044216523032f563c61ea76dec158b52d1333050b0c5d830225c5ad2d42211368d88f8ce29901b4a2db9d20cc32d75255ac75991946a95c2e08d557d2c8d85d7118c376990a3495545365cb1132e88272c1dee0729670898f54a0a9464b96a8955e08a542158b002122142b82035fa1aa5232e6a8a839b60a6851a6604f36dc6d4b171022
                  else
                    0xb011446274990790b972a4d0c658a5459060f75e125cb23d0ae0ee5dc106559626cdac5b5840b5e2ad2772ac2c2b06e4a83f66ba56cc98bb112a2d0bc6c2c01ef9a037cd8dd42889a8602e59be5b3e02b4cfa607ad7d80ebcb075e482eebfaa781d444f185a707484e5d1cb941cb5445b142f1d392e45c62c5a10b484fa95c7036021663989b7e81322a509206503229e3428b24051c8462d5c85cc272fa74de0db41994486362000712baebd79ba728a868b77606410e1e04bbd3403c356111e
            else
              if c < 2 then
                if c < 1 then
                  0xad4a3495b1a12aaca5b352166b8860461a6775540a1a2a5a30ec500d48b81dc694144aaadcd3a732ce2ac06ea17a8a8a175e96f19227879dbf004c4746dd5c4e8594c00a519682cacac836e4b93b516bd84784c600516c84a59cac7ae8dcc2a851bfbb82dabc11050597416aa983074e4e682ab0096a04a6b558278042164131da0743eb834ea17bd133293b90f10b6573584facc1040370ed5b0c85f117319609651198c563c69f8b82fac9f025264949ebe92414dc5240ed95e48d12a54a025
                else
                  0xac1d09b3c61953546111162da84daf5514626bdcd63ace12874dc7013f16ea3a210ed371010301af57c26cd56c568011d26705bb2829273c677a5a3641818ab449b220cb14bf2c02f3d8c8d6dd7a094ca8c54a07121035a193eb538d640935c49c4d7b16e83ba99d228d7ebd91c5d9099892c041e715b5bc0ea115d3c68e7364fc1b55191f688281d26dc68966b5432a6e60ccbc1e186125495610da14c5c06594a4cef2dad3182326d0b4f9f21f4c5e024579294eda16d5a589516258c159d15
              else
                if c < 3 then
                  0x88ace53414564840321bf70e67ae74d9e1b051544c737dd9c871064440200870740e136cee82e26c481d32e9911905074cc05cb048081e5d6a7ebba1468ddd7cba705b6b528f561951c2b2e19a2555536a70543b7edd80508f2c58768441a8ce260a610158d7068083aee570db868d3f468ae0186f0c8fb03075644ed25cb04eab76cccbc00a045de1ca641464faf325f0d0b16701ea8bd4a948bab6f5668582c376d1c8110a97d8466d18c1674e9d8442a5116a1c5e4cda24a112dab6a624f1c
                else
                  0xb7d64f7b75580286e1ce8b68a288b5e90132260b16ed629811699a54c81f0d5b3ae427105db86c791b12048fae0806c229cbc12d70bcbc702b48a5329e7123f4aaad8028c0a832c8b23c280328aba54e3c4060f5c4114002a04259c7994f42504b6af3523c6b55a4f0f62c467699e2cbcb5a123a45a901d0ec9f0c3aec69b18797830a15976ce5a23ef445c80b5d51ac95f505cb2306a264a2616ead99a7068248090197a2424922a315b01d668b3b2b66178ae544dac719cc13290a0537863d
        else
          if b < 4 then
            if c < 1 then
              0x30ceb17ad5c133312c2c34b3ca1b6d24a92ab80f980505ac82f104b8496c92caacf01d3f3ecd18e4a9b328a8a37471a3a64d48e36732a537a6962b5089633f730894b04d960a54a65028180508b48574a581cfdc7868ea06f3644514cecc50e08b4e1cfdbd81679a27b6fd1197a60f2b8ca0618628ecb1300a8ce0ecf05d76f5f3a360214bb934c96930d85c5e6c1195a32eb758a502c32ca02206012a1570429ab704eb70b01d98a51e7b50422b5980c270e9c080bdad0a0d73485a0c83253d9
            else
              if c < 2 then
                0x6a96f096d2ce25004e234049469c8d41b5e72c272994bed2ba27d13d8380d3c28b2430401212a3e199ad7ee9a0c31625a640427a30781e85a6c92cc5a66390164dad4601ebb7891968228add230ec812fc0d235298307243d1deb00e2148f714e1181331b2a6c8561c37294c9c166583b60c42e7b3d605485ae9624caccb6c5c04e971230e2b7038824fc1162e82a528c8650ca1515b50839a92a6e69a50c183451409c504e54d112009edf78a850db43d12b0d75a906eddc3c62fa6a56eadfca
              else
                0x9f15880495661747163297050959786de37ba3941310cad1c8159a91909d0d35ae2b22c00411f020ea36745661c1e42f1028320a41734e2b7579fbe9549706536ea306616ec926315afb17dd8572387a11a91dd63ee0e4d9958c0e209a8a44ae1706bc405b7705a6493f0269fbb019b855783d61040f9d40a1b54ad11f992d10f077e745ca86013cb889d5d266f43bc3489355b1687302556c411e06714191515e1a12a46b4c4bd89ae70385f216d730800bf8ebda57214f00b1c7dcd1a042aaa
          else
            if b < 5 then
              if c < 1 then
                0xc1080a810b825c6cba2822e8261b48454da4162e09a2549d3b036f58409ed1e8ae43de2161f2e7e46f242aa494c74f1e9ca90804c267d3a84cb6090ad7dedab11acd120ae339172530f0c6cd2a2e5da839cd23425b683b82c6cacb86eea9020a8fd288b56800701bca271ebad72345c81e6ef4862157848a2138808c103c8b29e395b81007276ef9f2a8222e3c24e0f8e123a87d41a9f8c2409e82ce8b842ca2d6b36275b99341da571024f5c36bd164baa296285e5250d1e281c5de221969cce
              else
                0x1452a279cba4dd7d718cd361c80f6421c1396f81846a3435c06e649b6e7d2baa92250960e48db88c9abd63383bc3a1a65d840ca183e90b4a5d09f44a4f6ab96d123c224a505344304560ab55bd41293b0bc4d809317cc5a4e0604f1a569d712a0316ad6c6907d6d03a82b8489104de8180f2183585700825562868042028477e3ca6e7eeb64761e05333c35290ca7a98405541691d4c358cd5402ae9f337a0ebc63d42fc1a0800bbc0089044e62a22722c43a3a2db4a605219b38b8f3d4d5134d
            else
              0x5b16e424aa51d9a22ee983f7c01ebaad83a4f4a2595c19ec448b69e0884e220331dec6be194afba59238c17e044600892f265e2040cf4a099112d3d1ec9eca05562408c5cb878910700c0e625688645086b115c54a796189e3c12202d01c27e6ac9a1f1643c66b0fde24e86b8368c0d346f04234cb55c41c0e8ba425a38140fe4407f0a49f0a5243cac3e204a7459d34509edb1aaa51b9edd88aa020e053cf644aad1c5be643544cab69b8468e42bdb6f29c44ea5414b442a8a626a9147732bd6
      else
        if a < 17 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x9c42ba3a340f3d6068a94b4f962f943e61193758801410397356ef980b24441a12e6859901c00bcc66b4a68258e56b893f78aab510355c9b72bd23d285ee240881d582ea6cd4a68af928b64c888a8dbbd1e417a0605145a0d5e7c237806920172402aca858f72e1d1a8b0884c03167b2393cedabf55eb6b09d2103775a8f6e04ed55cf2fae3c7ee8cace67903ae13100c70a0e18b142342e2da2225915b32bedd2b830726bf16d0ca2b8a9559661058ec695aa2a5996951ef890d1572e8e7a32b
                else
                  0xbd24f3f477c19d12ee4a9107ae3f267678a8a5ca39b6c4297815abe001806cd4cd868e98faca97031c87671e41985457cb2d2c6977d356232d54f1f1070e5884399297d60330314d991b2a24466d82922a7797302c0cd968d69a1a8129a260eac697bebd8263ebe91fad18f2340b568a6e761d3889d0de5d5a84d58cae2142a4fbd6f3dbdd491e24c7206746480854c3efc12b86f130b603882d98ce2d6ac6b042be0151452847a92960f2d94c09dd2f5e08758317588809c982b68c2b4470336
              else
                if c < 3 then
                  0x4d831500b68d20d69d41285d59fbf1619c7250c99660ee8694c0518a7580bc9495bd4b83c41cb8a3002b2acdce16bd7cd0e6cbc9693c2a068fe2506cc04ca67618ad4ef26babaeaaa88e1a0821002a600cae4bd1e04ed02e02ba9b4aeca80cb9d002d06d370c267291e9d183bb5c7c3b542caf195a3930a92fe04839f150016a4626e8e407f4549f64d9e48083c8d3b654f2c4f829c56ace0af8f201585ac61b70e15f54316adaeb4b62df033ec4304bc1ac667d6cc070c1a7366134d82b4a5f
                else
                  if c < 4 then
                    0x81640998166642b7552b73d1afcc350dfb17f46899aefd6db1ed1db600eee486c1439f7aae84411105d566a4d5b68ba532864228242daf5852296b2473a5123c7e1051566a571a3e61690da2b2b5117b178f171e874a155224e1d4873edd4c0c0c8237501163c8e697b381136a548b8f066d8228382a3c29767186ee1ed053084986b6e3cb5414e8798c889a1115c2776fda1a8426cc4b40cf0ca12ea9707350d520edb3cc0b87863c84e3590852cc7641cd2b6c63114cc02ca0489f180d18c01
                  else
                    0xb2f9ca550cad328680ed8865e65d421c62d87024cc244d543b308d3fbb55c19c0b463a0b20a2470b1f15bcd938b8c75ebf557aa5a4cb5bba7d05d2578259127231f346a609801932c47ac68e4e06dc11476d0e03aaa2593363279555211da782cbbe6a5949778ca9c87b7cc47af56cae3ac475e36295899b38c89717da5c96f082014821075342d9f74316c9b8886d441061801c2d8ac415e00088be330656cf30a15435b35146066d2eb1e85514cd4b781adae9975343113b245348d07ac428d
            else
              if c < 2 then
                if c < 1 then
                  0xbb5ce43561c38842a4592794cac61008c5204e244ea0c89862aecc3a5b44f094259e5e106c628a76155ea1668941ac6a8456f1b5c472131205259b75f6ea360cbd41d94d648f36188929cbafcb3239855172a0cdb77624f765972fbcfae3f806deaaaf7e90d231536004e9a548a958b528c91aa9c414be32f47304d70fbd86156860af28d31b0c984546d4dc134e9b62554f81288d68334f9d5669450070639aa57221599894e30138b2b22108c705174973175187552622fd80b105412c70c05
                else
                  0xaccdd480ac9186ed2007565aad58704baf1f4dd1f7d341c848ae7d3b8988876965423c014a08432648a4879c428a9c3bf512ea135909b455a330529581ed80a5c482089134f92b861f0649486084cc9bbec09d402aafa93a284a45c85e181478ecb96cd9222e1c75a12d80b2b2c5a92aef51302a6843643030570f1a93e82100da864ad257cfd7889471b4c19385bc891d52b9081f4034be8285f040c82ad515136d815280e6a292751a5e1b4ab5f7a511c14b1973e955c8c5854abad7f3d1aa
              else
                if c < 3 then
                  0x6b219b42a7702e94fd3085cfae3230e46111b1929814788015c19eb6155962eb8fed9122055a934f4dd03365f229c006b18aa4ec12c8b00ec16c2c76aedc957c102871b21d3c407af3f7a094c73d0ee8b8b10a5f37569ba647073a7d45da362b9aa02c0a40b82b8488580c1df674af23b05c038232a134b68b04c12f8c8210e28be700274a92a46bc6365dc61b389c6b492dc16c88fb819686a53657024786563a20856831601f56720dd2786764c4963995ea0141df4b08d35462a1d0aeeec07
                else
                  0x5c76ace2634c444e201377adc45368bad1a30e2282316af47816e6df50ed50094b5c04233cec490ba301164e1d5b2950d40ae9acda616da4be7051aa9107c8823eeb22074c262d15d1da08b0411eae6347cec41a7f19a3544721d42020641b9756a98d39280c030055042ca284c645c285484480a8db3d7601d81226013e505469371713b3902ac5ab6e5109593d59c8c8d1212146aca595580e93097540b7454244deb03b4350d03e7005f1d662b33e94b9c5c5aac6b0e671549026d0224dfca
          else
            if b < 3 then
              if c < 1 then
                0x5cda3221ce2daa0d586be3b312943c49dd97e692ca9a61996142aecc8e0c72f1ab57b07ea85cf24368d51262a381958ba87c193499cc1450410e88f65224440e38710b35e1519450a98936d4ae9a1c9c72c5815e308583b4afe73a3e7c8ac2e6063e9e0cebe7826d0f03040a12e7564a7f3110bb8548a9b154c0c9ca06bdb0e069e950588744f12237580b16be4dd31568dd0bb01d3d954d079982781d90a6c8307f801a9030602616705282f284d41d048156d4d85672794c94f55cb692b28de
              else
                if c < 2 then
                  0x42d9e056a4a1604f70bb6714a2201c5c0c38e0ec55b8e814fc0312318cbda1376dd2a2056c19028208005318bd638f4ca13c1c0dc7c700d49ec2ed03e2a03c122d8bf6cd534a5739cdbad0d78094cca03351d2011b35a1576d4baa50a600a233db0f7629d259301b4766aa02c8831ec68b2214e3958998b16a7a9ae5d73230a49b12d1859fba3ec9c6ab59b5a72478d78de1ba393ea2c7b1444c862eaa26c2d41e5800116315478852aede09271000466da9a52f291064c7048823002822115c9
                else
                  0x3b7ae449f4cacf208a5c9183e73728f6ec93278d428718b5f697cf273e9182734b4488363d98d8304c5f2486ac14442d2122c66b3a96a24f0e326e08f12440414e2209902895644af3282015126abaa8baa6cebaa67eebb93102de844d0a8264499a53554d05e4a0b69246cac3ce5cc5b491f0bbf71d8e3a65548097ac8796463a00eea5c4a902c38a27190cb2ccc5a0d58ed539487166a39d987710691850843e169d79f300ea24bb4e6b3720a9467320db28cdd11380b989d52269d96721395
            else
              if b < 4 then
                if c < 1 then
                  0x82266c20e5eaa0ac98cc3c06068b234825fb3246096c6da8a717e15caad924934a1c3f8b7d1bd7a0970c02b00cf26185d58e3cb344544c8f5a20b1d1c14a0107818c26ed1ed87e05e8b854d0dfa6581958869c9108187ab6565e232af0dc6a8e602a10b5cd6b90170e3818d21ab542c09ac973fbc811cc59828d1231d72d28e0483482de422f6303b143a55fc156525965664d5e1825b0362984188650801167297d8085b6f58030931ae4cb01a2d01156029413d5db853a5c33e4a5b63e6ef19
                else
                  0x96c41c0845805ea81838d5eb483c3e6ac006d0af2f81111551a752426e91acd70f6b22555ca862648453208400798102bb1a09909889ddc4180c6994a8475256309d39579e1b0ab83046b3178b08728a25c0700550956be08c05d50f1d881360db4f9702dd0668981a0534d305ad05030b707a170f02b754311cf6edd9b7087655b2e8c99f160968f7ad292d865501a4c2001b08827280890b5b3254abfb6b485d897261f9e9d93e224c5da98b571b922af43b738b2c813414c2d52d3a7e7c144
              else
                0x7381dba80f2a0060eaac79482e5e28346408e8841c4a8872b10dcb3b8f6831d9abdc84013602ab2425dd8008e27bca0e4d889deb320e6b488155d4c5206d60acae74092caf0e56ee70b3cd86dd44d948a640ca4436bdc4c26346312e1591c6106c22a25ad1c73523a4b71aece1141c282a0a5c914f528e42fd629260d98fbd5f00a560ae2ab00ef2596d9c4d755ebc1b25e88214c4a88bc4a81c32a824b9d109ab46ed7c2ba3ae04934d9ac6296ec6981dd5a16cd63db0f8b95503c1b94cbcea7
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x545d98c923dc015136bc79af4f099ec0bbf29203a826ace0c5d42d1f42e128b49320d67a20d29c0b91a498d8fe09e5a4ce28f2b961e98d14208ee0d40916d72648c3f87395b6ab0c25b32330452b6950616f6c0050055b43cecf9130ed2ca28548a52b2c19b2ef619e9914db79255b3ea925685a905c09b0c51de0a01e0282c870cb53ab5fa4fe9e04c48a280a515be04096dd8d25482480ac07a418c546f7a49bb5759b89cb6838bad509d8a0c9201702229549d959160a7da173af5d866f04b
                else
                  0xa982a926b05a499c40e89895650a00f4cb2aa3944c2e76e947128c180844ed854f4dbd06fea35931aed4b4594410e346c170ea7597f267d3004c6a1bea6c8f211129677761940a6cf4f2a219dbc12652faf760849892abd0cae127193ed49acf2845ae90e388a6ea8a2c8dda019516da812c0b51904087034134c220921b9c24bd34869c328b42d56112ee8c4eed6cabf222b85a650108912dc1b28af8a840929db4e89a30d50eac26325d28374548a4185505364da151094bb16aed593c09244
              else
                if c < 3 then
                  0xb0927bc6b1ab1f86c4655acbd48b9a0af98b16e6c520612df894df94637daa15d2ab02bf19b0a222ced8b29e1bdbaf2851575e9aa830625d76927af6b4a5de9214fe01d8283eb75c4a734fcc915ee4dccb630d0a58ee02f30ae21b78003345ef094c32faf3f3650c945375898a4e18aa1ad12147ea2d58ba041d2630da3e50ccf91208e9599b6689c84e4edc6e3ee50511d92b972e5ca88ed61aacaa2c29619f89803424b347634c3c45c8f2eda3cc822c40c1245e3f47413a77b32faca2b5108
                else
                  0x9f306a274de741245c2962b0883d5006d552c25638180e5590b6d80d6b3604b84c68243e447a6b03d5c8940e8a17018b05576a49374581900b41bb20842fdc7e7e90d731221d16f46962b751b76afc92a685638132269cabed880c492c5c022cd2b5be20a1374459376a3253b528e1542ccedc67468d443e552073889ab59575f31af461331265e0ca276dc934c0b0642aeb913ea27450442808a8f66a95a75a4c32e942a2d32025149d13507420886aae32b3340c9a440ea4faf5889f80e9884
            else
              if c < 1 then
                0x3b4cdb764c59d6333c20b7e1004084e080748a625c1681e0b5d6124f352898c5708a1560a47957c662272925442ad78edab032250955a0286632020b4a9e8f8966894b542f2d48eea03204042e001133a1a1a6463cae5908c9072d2ca8d1691789b1905e1b7577eea9980c4cc5b5ed9a06e1e3e8b6eb54ae36eb0af5e7cb7a9d90fa604a549f7664f061d8077e52f0e3092e87aea0b033a45f5a7462f2224692428cb0b11a3725934b1969e750139848190b7713ce1f0e09e4f1cce3df025ee00
              else
                if c < 2 then
                  0x590912b860af5086684340e3c3529969f172afd0a73f7efda8161290bae214a5f6d23b705e1dda06118d4ef17226122e0600053d42535ed44b38636548c1966362180425e047886a20f20f1f9d60d55145925889244ea2c77805bd8561c57ae5cd42704c89c4a86bd75c9432312b2d12aa9429965212ae5ec6c3e24a2a1da859b589cb4622be5d7a50d6af527d02d9fa266bd1a536820854551b314e900244d5ca97051a9ae7e7401d449c97636a4685084b27cfc45d74726e0a1507c43ce92d4
                else
                  0xacf23b0a1194ae8a4000c76b45a8c0641bf18d6e3e6c74592c00241652ea196bcd86a41cd6283aac80c4a442010a0e5a21b739dce7800ab8509954b4f2982d1eca5dabf1e2cdad46eb520cecb5b772d1e5c788b42818b0e8a89d251f5ab959e16a46720a12c1c6a821c1642c920ba59f236ef3698996368cd6edfb156751a96640400fe920410ac5ab141427448a151bef0219894c81488b604836eef056a25ec15859d4ba658b9a4caa805874add63516ddbb45ea5e74266b260b9b41b6ec0bd
          else
            if b < 3 then
              if c < 1 then
                0x5042f9d424905c3b6702640a0787a400740ae9addd0e648861af0eae1c2891794366a880b220fab785411d79cb0ad597a36a220254b0d8b630697974e752c794a002caa366c1351501a48b300054621d11d01c8d0b31742408d6d63c66812560ce04551619a1340db88095b82635034a2e61ac84a364c7286831078805860c144c7b01845876657a032229a06401e478c8a2da9a500a92842c4b8f5afba9e4c69a4f0a84c74ec4b3b942abe169a74895482cb4206dd04159bc57a8015a8970a54
              else
                0x78665af77806100ea2cdb5b18d364f651dba600527ba786d48cce7d41a657936f20c06af8109098aad353b6e6a922f59c6868c4df4b4c18f34e6d1428d024d565c19070d02db202d91a0ae0f9e3e5015a227881c0290719613608e90685a646f67d0bb746d2000d5a5370db2a2b08108051701815118d54efcc1fbb09e8ea40974e70c4a1da95dc133b02b43b05403908c8ab04cddc9e5620f1201382ac435282136388431e34dc5a0c49bc5f4d42da7164db9e78e2ab08cea464ed5036478ecd
            else
              0x2345e37356929c0cd90c5b661cbe746ad2b9f444bd3e2ee3e9b4d1175e26b008b4e9494048eab000964240c114540d88aead39b443e1c28ea9398c03b04931a3590416b0c1036106f8e10d9ba256e845d77260dda25aa999b30c33a6064c81a46f86bc35a841371cad1776a0584484409eb12183519229520531732fc55b36c562f1850ddc82b84c63b5d7131e1289a8f14f96b2de1929644c2c40f5f302ceed9b8ac0bab427a20e453a80810785b258e0e4e8ed9cd80e50e2738c4d916c001bc
    else
      if a < 19 then
        if b < 1 then
          if c < 1 then
            0x5c848b78b6a2806371a3c0e76285868a11d8e90e810cf4dd3784050836e4299451235d05604410e767ac2c3c6ac808d12801707119006f109a49704248d45e02adbbd0030d1f7d3a2ca422dfa21462cd4987981e6a702e000b8bd3424e9431d34fd54974faf546d943866269810391c86d00452b10dcbc113d8c1620599a3c5e23d197049a8041bbb472c63a40659c9a43685c6ed4fc4aef525f5c09d44381ce421edc515216a12d1eb83d6513d650451d93868d1c9b4a741809e0e929194c44c
          else
            if c < 2 then
              0xf39d172850fad1c82fbe3740c8345743a1196d64f9f3813d767cf8f411022c555983570768d0422cd980084bd6156e830ae7d6ba3d11f1612e4ddb60a291f046d03c47459102a66da94d76186864c449c0e9637b026b82bc004cc9aa01803e9e51d004955db26a052289c502ad3560f1c9208e26f17c18e1ddaf015d0a0373a3345ccd386240a29f5ec7052bc59f1f6a6ed039255b856b3073912c4332a672d3484c0db08e52a2f900e45e01683158161c8fa52489c229130cb656441145d3c7
            else
              0xb10edc6981e99866e0f08377825d9029782722a9b32346bcb748192c0b360036366334315695b1871c1cbab589456688848b59bc9bb618cfb476716b2b0327574af2b2242a16a6e193f6ae054aa76a488b8b15d0aa15dcb1f513ae2e8deb3511a4c712086ce0e0e65e36ad3838c15057b4d6f3da901eab90e0232bb44060a7314c91055bdf22e103dc00a008b345d9e14700d3acf92332b04912bb72b2b0a0809c355088732ce8412408d96693aa0f1921c2f868af36a5455411ad1d375cf4959
        else
          if b < 2 then
            if c < 1 then
              0xa07df943c8180f5815c3a94a5119835205fa4197ce234c55cae78e32496075c1c44d2e02ee6dd8f028d13470ab5aa0c8bf403c49c009e2ad0c21b2292d0f0246dcbe0598035a66380369e1931d8a95190328cc8772da98242b5f4c8b5cf1bb500d12c0acbbd8d5a50cc02dd8c3cd228ba71054cbc39635993083e206cccf7b6eebb51091954f352224376ab08214b19a8a11df5c3aac46acd0a79b158237781738bf4a853b201ad87e126d1ba1e2c83978daac0e9147084e5d12ce4693154a489
            else
              0xa1322222a483bd84998adc05844460f88bb6e3d65526751a1725c3043f0e49f9711d95b2e84462b0ebc15244a2b730c79c5566f499c115ad7f088d94692fdeb266a1a7b1000904a2dd53916c278711c33040869f0365c4f1670e3070768822b1a9a3141a4d83ea4210bd70f54ac861119e223d0490ead734f4a4e65370145c8d40c5722d86460c792234c05f6ec9b579889510804034e003db859a8e0d292e900769451a374d011abac605d8a099823e1d14f3094a0620ed0838ed2a52781d5c8
          else
            0x1d623d9b711cacaa68d9f93254156f158cf5d32cb2906a54b1ebc8d510d47112570a97b24f04436fa4c980658d41af499171567b89a71c0c864678d924c9bd3aea2d53c209d212be8d8bc4e128872c4b24ac95b8b42270a046c808bb6e1887d42a3328ed2c136e5b2b00d649b46b46149b740c462e59a598087ad6a5193042726b490811363e5952668d123806b0b9e23790d24ce18c0467e18d2f48ed94550495a404e5c5572049bf06d14ba347aa32da484c048888636d55d5a02cd6284dcaf
      else
        if a < 20 then
          if b < 1 then
            if c < 1 then
              0x6d7892a0a070544104f339c94c227665e32a14a80bbe804225ed220d8d388007009786794db5d40b493544e85b74a2cf1e257901e66b6eb46f742989cd5e0f1845533a0d1925b952e8e5e0d8d37982ad01f20e99a54cb2b44f51df25511357c567589e45e4dae18ebf4f30fad94f2e0f5a40644c169e2a58f94561cda99462a27036f38fd66b74a5cbc6c45f8b6421c56c5d2082652b3165e65674aef0e894c20a66157dd99417b526aaf41572dcdd33760343319516280075e7b4e9997f56687
            else
              0x5a69e8180a1fc06b71e8e3d66f87514c7315ad032b54b414b95355a2b2520d32d2c911687ee564802c098a8161b971800e6ae44b962612da17390d590121b24c82cbe725add4b42610f6326834873960ea919a26ac042b19f1801f461e14faa0e23f436c3081acd1c2350d2306716f0d7eb4eb6040999c4af995e2eee0a26b79d2590914036f108b01a44924b329da7877143c95343833a7ae483452f5b9895dc310b02a54118ccd3e12b6064869b83d32f03697014932da7bd6310bcf2949427
          else
            0x42b4b28388cc4d272e017561ea8e8404c303474c8b8235e885cbcb9caf4ef411d11588be3e61192a5e3502281ab3351f4b767e5d6166a21f109621c5678fb7bf0c721b30a4357854159064d34f7a320341b7ab39312ceb254c1b572d5db5a1b341b82f6ea824759ea97b6d1ac94ccf081e78ba45e6414874152d16081d90b765f9a7616856a8ba630669045438fc05baa8a48a6821a1994cecbd228f02136087a060bdba67176cdb0565131000018298120bb2918a39825439448353bd30711ab
        else
          0x1a44350761d813a781faf2ac86cfb4ea182449ad235ad1d2e1efdaae1511c94b71ead6bf5cf896cfcd83aca8b98877a0a0b496e853a844c9943dc817ce85383c5041f9b2cc903e587c86d6a2b2842a331943120ca11d287290ecb56456420647c118697663d3f4eb02369683e2e68923ab593410ce860c722e9277ebcf98756c6aab761b272ecaf068c144aa1ae86254ce279494b05b79c0673f8d15e1d6f4ec890b3af5616670487436d36622ce331ef5032794e43d2caa2d932799bd425218a

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 5760)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2880)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1440)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 720)) &&& 0xffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 360)) &&& 0xffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff
  let x := (x ||| (x <<< 180)) &&& 0xfffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000fffffff
  let x := (x ||| (x <<< 90)) &&& 0x3fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff00000000000000000000003fff
  let x := (x ||| (x <<< 45)) &&& 0x7f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f000000000007f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 97 52 127 35184372088831 220 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 52 :=
  certifiedLie 97 52 127 35184372088831 220 pick data valid

#print axioms TasakaFour.Packed.N052.iso
end TasakaFour.Packed.N052
