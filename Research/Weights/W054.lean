import FourLieCertificate

/-! Kernel-checked witness for weight 54. -/
namespace TasakaFour.Packed.N054
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 21 :=
  if i < 125 then
    if i < 62 then
      if i < 31 then
        if i < 15 then
          if i < 7 then
            if i < 3 then
              if i < 1 then
                ⟨0,1,0,20,rfl⟩
              else
                if i < 2 then
                  ⟨0,1,1,19,rfl⟩
                else
                  ⟨0,1,2,18,rfl⟩
            else
              if i < 5 then
                if i < 4 then
                  ⟨0,1,3,17,rfl⟩
                else
                  ⟨0,1,4,16,rfl⟩
              else
                if i < 6 then
                  ⟨0,1,5,15,rfl⟩
                else
                  ⟨0,1,6,14,rfl⟩
          else
            if i < 11 then
              if i < 9 then
                if i < 8 then
                  ⟨0,1,7,13,rfl⟩
                else
                  ⟨0,1,8,12,rfl⟩
              else
                if i < 10 then
                  ⟨0,1,9,11,rfl⟩
                else
                  ⟨0,1,10,10,rfl⟩
            else
              if i < 13 then
                if i < 12 then
                  ⟨0,1,11,9,rfl⟩
                else
                  ⟨0,1,12,8,rfl⟩
              else
                if i < 14 then
                  ⟨0,1,13,7,rfl⟩
                else
                  ⟨0,1,14,6,rfl⟩
        else
          if i < 23 then
            if i < 19 then
              if i < 17 then
                if i < 16 then
                  ⟨0,1,15,5,rfl⟩
                else
                  ⟨0,1,16,4,rfl⟩
              else
                if i < 18 then
                  ⟨0,1,17,3,rfl⟩
                else
                  ⟨0,2,0,19,rfl⟩
            else
              if i < 21 then
                if i < 20 then
                  ⟨0,2,1,18,rfl⟩
                else
                  ⟨0,2,2,17,rfl⟩
              else
                if i < 22 then
                  ⟨0,2,3,16,rfl⟩
                else
                  ⟨0,2,4,15,rfl⟩
          else
            if i < 27 then
              if i < 25 then
                if i < 24 then
                  ⟨0,2,5,14,rfl⟩
                else
                  ⟨0,2,6,13,rfl⟩
              else
                if i < 26 then
                  ⟨0,2,7,12,rfl⟩
                else
                  ⟨0,2,8,11,rfl⟩
            else
              if i < 29 then
                if i < 28 then
                  ⟨0,2,9,10,rfl⟩
                else
                  ⟨0,2,10,9,rfl⟩
              else
                if i < 30 then
                  ⟨0,2,11,8,rfl⟩
                else
                  ⟨0,2,12,7,rfl⟩
      else
        if i < 46 then
          if i < 38 then
            if i < 34 then
              if i < 32 then
                ⟨0,2,13,6,rfl⟩
              else
                if i < 33 then
                  ⟨0,2,14,5,rfl⟩
                else
                  ⟨0,2,15,4,rfl⟩
            else
              if i < 36 then
                if i < 35 then
                  ⟨0,2,16,3,rfl⟩
                else
                  ⟨0,3,1,17,rfl⟩
              else
                if i < 37 then
                  ⟨0,3,2,16,rfl⟩
                else
                  ⟨0,3,3,15,rfl⟩
          else
            if i < 42 then
              if i < 40 then
                if i < 39 then
                  ⟨0,3,4,14,rfl⟩
                else
                  ⟨0,3,5,13,rfl⟩
              else
                if i < 41 then
                  ⟨0,3,6,12,rfl⟩
                else
                  ⟨0,3,7,11,rfl⟩
            else
              if i < 44 then
                if i < 43 then
                  ⟨0,3,8,10,rfl⟩
                else
                  ⟨0,3,9,9,rfl⟩
              else
                if i < 45 then
                  ⟨0,3,10,8,rfl⟩
                else
                  ⟨0,3,11,7,rfl⟩
        else
          if i < 54 then
            if i < 50 then
              if i < 48 then
                if i < 47 then
                  ⟨0,3,12,6,rfl⟩
                else
                  ⟨0,3,13,5,rfl⟩
              else
                if i < 49 then
                  ⟨0,3,14,4,rfl⟩
                else
                  ⟨0,3,15,3,rfl⟩
            else
              if i < 52 then
                if i < 51 then
                  ⟨0,4,0,17,rfl⟩
                else
                  ⟨0,4,1,16,rfl⟩
              else
                if i < 53 then
                  ⟨0,4,2,15,rfl⟩
                else
                  ⟨0,4,3,14,rfl⟩
          else
            if i < 58 then
              if i < 56 then
                if i < 55 then
                  ⟨0,4,4,13,rfl⟩
                else
                  ⟨0,4,5,12,rfl⟩
              else
                if i < 57 then
                  ⟨0,4,6,11,rfl⟩
                else
                  ⟨0,4,7,10,rfl⟩
            else
              if i < 60 then
                if i < 59 then
                  ⟨0,4,8,9,rfl⟩
                else
                  ⟨0,4,9,8,rfl⟩
              else
                if i < 61 then
                  ⟨0,4,10,7,rfl⟩
                else
                  ⟨0,4,11,6,rfl⟩
    else
      if i < 93 then
        if i < 77 then
          if i < 69 then
            if i < 65 then
              if i < 63 then
                ⟨0,4,12,5,rfl⟩
              else
                if i < 64 then
                  ⟨0,4,13,4,rfl⟩
                else
                  ⟨0,4,14,3,rfl⟩
            else
              if i < 67 then
                if i < 66 then
                  ⟨0,5,1,15,rfl⟩
                else
                  ⟨0,5,2,14,rfl⟩
              else
                if i < 68 then
                  ⟨0,5,3,13,rfl⟩
                else
                  ⟨0,5,4,12,rfl⟩
          else
            if i < 73 then
              if i < 71 then
                if i < 70 then
                  ⟨0,5,5,11,rfl⟩
                else
                  ⟨0,5,6,10,rfl⟩
              else
                if i < 72 then
                  ⟨0,5,7,9,rfl⟩
                else
                  ⟨0,5,8,8,rfl⟩
            else
              if i < 75 then
                if i < 74 then
                  ⟨0,5,9,7,rfl⟩
                else
                  ⟨0,5,10,6,rfl⟩
              else
                if i < 76 then
                  ⟨0,5,11,5,rfl⟩
                else
                  ⟨0,5,12,4,rfl⟩
        else
          if i < 85 then
            if i < 81 then
              if i < 79 then
                if i < 78 then
                  ⟨0,5,13,3,rfl⟩
                else
                  ⟨0,5,14,2,rfl⟩
              else
                if i < 80 then
                  ⟨0,6,1,14,rfl⟩
                else
                  ⟨0,6,2,13,rfl⟩
            else
              if i < 83 then
                if i < 82 then
                  ⟨0,6,3,12,rfl⟩
                else
                  ⟨0,6,4,11,rfl⟩
              else
                if i < 84 then
                  ⟨0,6,5,10,rfl⟩
                else
                  ⟨0,6,6,9,rfl⟩
          else
            if i < 89 then
              if i < 87 then
                if i < 86 then
                  ⟨0,6,7,8,rfl⟩
                else
                  ⟨0,6,8,7,rfl⟩
              else
                if i < 88 then
                  ⟨0,6,9,6,rfl⟩
                else
                  ⟨0,6,10,5,rfl⟩
            else
              if i < 91 then
                if i < 90 then
                  ⟨0,6,11,4,rfl⟩
                else
                  ⟨0,6,12,3,rfl⟩
              else
                if i < 92 then
                  ⟨0,7,1,13,rfl⟩
                else
                  ⟨0,7,2,12,rfl⟩
      else
        if i < 109 then
          if i < 101 then
            if i < 97 then
              if i < 95 then
                if i < 94 then
                  ⟨0,7,3,11,rfl⟩
                else
                  ⟨0,7,4,10,rfl⟩
              else
                if i < 96 then
                  ⟨0,7,5,9,rfl⟩
                else
                  ⟨0,7,6,8,rfl⟩
            else
              if i < 99 then
                if i < 98 then
                  ⟨0,7,7,7,rfl⟩
                else
                  ⟨0,7,8,6,rfl⟩
              else
                if i < 100 then
                  ⟨0,7,9,5,rfl⟩
                else
                  ⟨0,7,10,4,rfl⟩
          else
            if i < 105 then
              if i < 103 then
                if i < 102 then
                  ⟨0,7,11,3,rfl⟩
                else
                  ⟨0,7,12,2,rfl⟩
              else
                if i < 104 then
                  ⟨0,8,2,11,rfl⟩
                else
                  ⟨0,8,3,10,rfl⟩
            else
              if i < 107 then
                if i < 106 then
                  ⟨0,8,4,9,rfl⟩
                else
                  ⟨0,8,5,8,rfl⟩
              else
                if i < 108 then
                  ⟨0,8,6,7,rfl⟩
                else
                  ⟨0,8,7,6,rfl⟩
        else
          if i < 117 then
            if i < 113 then
              if i < 111 then
                if i < 110 then
                  ⟨0,8,8,5,rfl⟩
                else
                  ⟨0,8,9,4,rfl⟩
              else
                if i < 112 then
                  ⟨0,8,10,3,rfl⟩
                else
                  ⟨0,8,11,2,rfl⟩
            else
              if i < 115 then
                if i < 114 then
                  ⟨0,9,1,11,rfl⟩
                else
                  ⟨0,9,2,10,rfl⟩
              else
                if i < 116 then
                  ⟨0,9,3,9,rfl⟩
                else
                  ⟨0,9,4,8,rfl⟩
          else
            if i < 121 then
              if i < 119 then
                if i < 118 then
                  ⟨0,9,5,7,rfl⟩
                else
                  ⟨0,9,6,6,rfl⟩
              else
                if i < 120 then
                  ⟨0,9,7,5,rfl⟩
                else
                  ⟨0,9,8,4,rfl⟩
            else
              if i < 123 then
                if i < 122 then
                  ⟨0,9,9,3,rfl⟩
                else
                  ⟨0,9,10,2,rfl⟩
              else
                if i < 124 then
                  ⟨0,10,2,9,rfl⟩
                else
                  ⟨0,10,3,8,rfl⟩
  else
    if i < 187 then
      if i < 156 then
        if i < 140 then
          if i < 132 then
            if i < 128 then
              if i < 126 then
                ⟨0,10,4,7,rfl⟩
              else
                if i < 127 then
                  ⟨0,10,5,6,rfl⟩
                else
                  ⟨0,10,6,5,rfl⟩
            else
              if i < 130 then
                if i < 129 then
                  ⟨0,10,7,4,rfl⟩
                else
                  ⟨0,10,8,3,rfl⟩
              else
                if i < 131 then
                  ⟨0,10,9,2,rfl⟩
                else
                  ⟨0,11,2,8,rfl⟩
          else
            if i < 136 then
              if i < 134 then
                if i < 133 then
                  ⟨0,11,3,7,rfl⟩
                else
                  ⟨0,11,4,6,rfl⟩
              else
                if i < 135 then
                  ⟨0,11,5,5,rfl⟩
                else
                  ⟨0,11,6,4,rfl⟩
            else
              if i < 138 then
                if i < 137 then
                  ⟨0,11,7,3,rfl⟩
                else
                  ⟨0,11,8,2,rfl⟩
              else
                if i < 139 then
                  ⟨0,12,2,7,rfl⟩
                else
                  ⟨0,12,3,6,rfl⟩
        else
          if i < 148 then
            if i < 144 then
              if i < 142 then
                if i < 141 then
                  ⟨0,12,4,5,rfl⟩
                else
                  ⟨0,12,5,4,rfl⟩
              else
                if i < 143 then
                  ⟨0,12,6,3,rfl⟩
                else
                  ⟨0,13,3,5,rfl⟩
            else
              if i < 146 then
                if i < 145 then
                  ⟨0,13,4,4,rfl⟩
                else
                  ⟨0,13,5,3,rfl⟩
              else
                if i < 147 then
                  ⟨0,13,6,2,rfl⟩
                else
                  ⟨0,14,2,5,rfl⟩
          else
            if i < 152 then
              if i < 150 then
                if i < 149 then
                  ⟨0,14,3,4,rfl⟩
                else
                  ⟨0,14,4,3,rfl⟩
              else
                if i < 151 then
                  ⟨0,14,5,2,rfl⟩
                else
                  ⟨1,3,1,16,rfl⟩
            else
              if i < 154 then
                if i < 153 then
                  ⟨1,3,2,15,rfl⟩
                else
                  ⟨1,3,3,14,rfl⟩
              else
                if i < 155 then
                  ⟨1,3,4,13,rfl⟩
                else
                  ⟨1,3,5,12,rfl⟩
      else
        if i < 171 then
          if i < 163 then
            if i < 159 then
              if i < 157 then
                ⟨1,3,6,11,rfl⟩
              else
                if i < 158 then
                  ⟨1,3,7,10,rfl⟩
                else
                  ⟨1,3,8,9,rfl⟩
            else
              if i < 161 then
                if i < 160 then
                  ⟨1,3,9,8,rfl⟩
                else
                  ⟨1,3,10,7,rfl⟩
              else
                if i < 162 then
                  ⟨1,3,11,6,rfl⟩
                else
                  ⟨1,3,12,5,rfl⟩
          else
            if i < 167 then
              if i < 165 then
                if i < 164 then
                  ⟨1,3,13,4,rfl⟩
                else
                  ⟨1,4,2,14,rfl⟩
              else
                if i < 166 then
                  ⟨1,4,3,13,rfl⟩
                else
                  ⟨1,4,4,12,rfl⟩
            else
              if i < 169 then
                if i < 168 then
                  ⟨1,4,5,11,rfl⟩
                else
                  ⟨1,4,6,10,rfl⟩
              else
                if i < 170 then
                  ⟨1,4,7,9,rfl⟩
                else
                  ⟨1,4,8,8,rfl⟩
        else
          if i < 179 then
            if i < 175 then
              if i < 173 then
                if i < 172 then
                  ⟨1,4,9,7,rfl⟩
                else
                  ⟨1,4,10,6,rfl⟩
              else
                if i < 174 then
                  ⟨1,4,11,5,rfl⟩
                else
                  ⟨1,4,12,4,rfl⟩
            else
              if i < 177 then
                if i < 176 then
                  ⟨1,4,13,3,rfl⟩
                else
                  ⟨1,5,2,13,rfl⟩
              else
                if i < 178 then
                  ⟨1,5,3,12,rfl⟩
                else
                  ⟨1,5,4,11,rfl⟩
          else
            if i < 183 then
              if i < 181 then
                if i < 180 then
                  ⟨1,5,5,10,rfl⟩
                else
                  ⟨1,5,6,9,rfl⟩
              else
                if i < 182 then
                  ⟨1,5,7,8,rfl⟩
                else
                  ⟨1,5,8,7,rfl⟩
            else
              if i < 185 then
                if i < 184 then
                  ⟨1,5,9,6,rfl⟩
                else
                  ⟨1,5,10,5,rfl⟩
              else
                if i < 186 then
                  ⟨1,5,11,4,rfl⟩
                else
                  ⟨1,6,2,12,rfl⟩
    else
      if i < 218 then
        if i < 202 then
          if i < 194 then
            if i < 190 then
              if i < 188 then
                ⟨1,6,3,11,rfl⟩
              else
                if i < 189 then
                  ⟨1,6,4,10,rfl⟩
                else
                  ⟨1,6,5,9,rfl⟩
            else
              if i < 192 then
                if i < 191 then
                  ⟨1,6,6,8,rfl⟩
                else
                  ⟨1,6,7,7,rfl⟩
              else
                if i < 193 then
                  ⟨1,6,8,6,rfl⟩
                else
                  ⟨1,6,9,5,rfl⟩
          else
            if i < 198 then
              if i < 196 then
                if i < 195 then
                  ⟨1,6,10,4,rfl⟩
                else
                  ⟨1,6,11,3,rfl⟩
              else
                if i < 197 then
                  ⟨1,7,3,10,rfl⟩
                else
                  ⟨1,7,4,9,rfl⟩
            else
              if i < 200 then
                if i < 199 then
                  ⟨1,7,5,8,rfl⟩
                else
                  ⟨1,7,6,7,rfl⟩
              else
                if i < 201 then
                  ⟨1,7,7,6,rfl⟩
                else
                  ⟨1,7,8,5,rfl⟩
        else
          if i < 210 then
            if i < 206 then
              if i < 204 then
                if i < 203 then
                  ⟨1,7,9,4,rfl⟩
                else
                  ⟨1,7,10,3,rfl⟩
              else
                if i < 205 then
                  ⟨1,8,2,10,rfl⟩
                else
                  ⟨1,8,3,9,rfl⟩
            else
              if i < 208 then
                if i < 207 then
                  ⟨1,8,4,8,rfl⟩
                else
                  ⟨1,8,5,7,rfl⟩
              else
                if i < 209 then
                  ⟨1,8,6,6,rfl⟩
                else
                  ⟨1,8,7,5,rfl⟩
          else
            if i < 214 then
              if i < 212 then
                if i < 211 then
                  ⟨1,8,8,4,rfl⟩
                else
                  ⟨1,8,9,3,rfl⟩
              else
                if i < 213 then
                  ⟨1,9,3,8,rfl⟩
                else
                  ⟨1,9,4,7,rfl⟩
            else
              if i < 216 then
                if i < 215 then
                  ⟨1,9,5,6,rfl⟩
                else
                  ⟨1,9,6,5,rfl⟩
              else
                if i < 217 then
                  ⟨1,9,7,4,rfl⟩
                else
                  ⟨1,9,8,3,rfl⟩
      else
        if i < 234 then
          if i < 226 then
            if i < 222 then
              if i < 220 then
                if i < 219 then
                  ⟨1,10,3,7,rfl⟩
                else
                  ⟨1,10,4,6,rfl⟩
              else
                if i < 221 then
                  ⟨1,10,5,5,rfl⟩
                else
                  ⟨1,10,6,4,rfl⟩
            else
              if i < 224 then
                if i < 223 then
                  ⟨1,10,7,3,rfl⟩
                else
                  ⟨1,11,3,6,rfl⟩
              else
                if i < 225 then
                  ⟨1,11,4,5,rfl⟩
                else
                  ⟨1,11,5,4,rfl⟩
          else
            if i < 230 then
              if i < 228 then
                if i < 227 then
                  ⟨1,12,4,4,rfl⟩
                else
                  ⟨2,5,3,11,rfl⟩
              else
                if i < 229 then
                  ⟨2,5,4,10,rfl⟩
                else
                  ⟨2,5,5,9,rfl⟩
            else
              if i < 232 then
                if i < 231 then
                  ⟨2,5,6,8,rfl⟩
                else
                  ⟨2,5,7,7,rfl⟩
              else
                if i < 233 then
                  ⟨2,5,8,6,rfl⟩
                else
                  ⟨2,5,9,5,rfl⟩
        else
          if i < 242 then
            if i < 238 then
              if i < 236 then
                if i < 235 then
                  ⟨2,5,10,4,rfl⟩
                else
                  ⟨2,6,4,9,rfl⟩
              else
                if i < 237 then
                  ⟨2,6,5,8,rfl⟩
                else
                  ⟨2,6,6,7,rfl⟩
            else
              if i < 240 then
                if i < 239 then
                  ⟨2,6,7,6,rfl⟩
                else
                  ⟨2,6,8,5,rfl⟩
              else
                if i < 241 then
                  ⟨2,6,9,4,rfl⟩
                else
                  ⟨2,7,4,8,rfl⟩
          else
            if i < 246 then
              if i < 244 then
                if i < 243 then
                  ⟨2,7,5,7,rfl⟩
                else
                  ⟨2,7,6,6,rfl⟩
              else
                if i < 245 then
                  ⟨2,7,7,5,rfl⟩
                else
                  ⟨2,7,8,4,rfl⟩
            else
              if i < 248 then
                if i < 247 then
                  ⟨2,8,4,7,rfl⟩
                else
                  ⟨2,8,5,6,rfl⟩
              else
                if i < 249 then
                  ⟨2,8,6,5,rfl⟩
                else
                  ⟨2,8,7,4,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 16 then
    if a < 13 then
      if a < 11 then
        0x0
      else
        if a < 12 then
          if b < 6 then
            if b < 3 then
              if b < 1 then
                if c < 10 then
                  0x0
                else
                  0xb177e441b8c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x0
            else
              if b < 4 then
                if c < 7 then
                  0x0
                else
                  0x58baf00c412c0ea095daf5b03703ec71f2a76301d9de1b7b9bcdba292858498bc42fa04dec5e03d4a5893c799c93723a007b58093ae29748d5bc3c0d711df156955074162d4af854c26dad04ad4a9ba92eedab1df15ec0db5435ed57d74f210712763652552d27021f4f326bc84ab2e173ee551190e794d2059ce3f2b21b622cef69266a1e5412deeea64033a38ef04899e216c508d2d76ed6db00a3ea46a115a7b04dfd284b968e4c8e362df74d5468aa4f438cf1c4090592da293
              else
                if b < 5 then
                  if c < 3 then
                    if c < 1 then
                      0x902321f36530ad27cc4d17059804c53df744efcb6fcae0b9a8318f9c1420aee11e04f886b2e426ddd7f0ef7790433dacc2782545aa3b3214c210fe9bc1a0353db3ab75ff043ccc2f9e33d53fa5b6ec6ead19e5d55048d451b2d64dcb0d88da4e8ad06b84305725ce02f10b33680e16b6e557d0909658ee0e9db2e0262cb6e80377b8ddafbb1e5cc15423c8674eed694d520d47d88ad9b48185d3a1a51097c47205715eab31b616b81827d73e4b8d98d0e5c03f069ab9d8953d41407
                    else
                      if c < 2 then
                        0x1350db679b753d01334dc57728440fa128227d16bbb2cc975e89eeb4b56e9a5e05d26265cd9de24460418018b294bd90e27710b22db85cd384202b5029b05f405dad1e6ea4783946292b76e60b83f0b5b4f3c3e7dda62894e761e46a978a61a2ddeb54b6935bdc9eb4c97ef33f4483a8a5ee90e896931067949bb33c13538d51ec269c5ed190b04ad6cb4881130677282457078ec5ca5d30dbe3b4a4daa99b4c36fa5098cb24edc89a555214904973c5b7e83af6202a52f1666b21b
                      else
                        0xbf6734365117ae70fb5d8b45dc3488132dd5ec780378280661cf2db21d4c09fc949ad751088e4db8eeeb844db1ac734b61c058a25bf659513b6c9c5c4a86ed21b4350a38580884371f8347cde84f0b0631324813098230aaaef23d5347c0672835aa200a28ec2ee479c0b73455e8982e1b08c74def6e1d85091a0cc2b5946e5504272af3e9466010ff380696b37e5c7711851cdd95894c7b53114bf59e7a9722a76e37cf03c9e94119e61c202eb1843b05b33edf9c3dcc08f517798
                  else
                    if c < 5 then
                      if c < 4 then
                        0x5618de60fec28f632c15895d772baad611e316f6713b2253004e74d596148290f32b729c82c3acee0bb6ea66d812c9f99cb7040049f50b01cba44897acf65d63858da1bbaade9ecac732701649ba409bce8a05ed80aa920b065a0c3cd4768e24b7c6db42b6efc5a91f42c9b43a341de84610970280678ac43bb78f5bc926cc7dc14ed73ad0ed0089f0712d9074a308608d602b1b5170bf09bb7c451734d3e884590391bd967831304ec68d982bebe5354314e49e0094b070ebf437a
                      else
                        0x41a7a6cc9688a83e6cee5b89ece0d1b2ef32d4a570013baad4924504428251f2b56b346b7ef7dacc2d6a0e26949357e95709ddb4fd4044b5967b80cc6b806f0cba77846986ee8c7be92df3574ee32c66e081b9920015d88967b2343952af09a5cafcaaaf9ddfc75f0b46de182e6d363f1736181920cd6a8a376b2f0c6174bc6d694a94d0a7637741dd03ac56added42039fc09875242b62c924099a0c6142b48b0e17251c6615d91299333906b7b55f59102f987485cf201226ace2
                    else
                      if c < 6 then
                        0x4452f40e4a9b0fbb64c4c3b73e59c04c8d6296c3819baf1c038757827ced18ad3c25c56fbd47b5e2c3a0a8eabc72e815cd5352080bc90a15347e031e1dd3654815d8b778e824d2e83a986879b9e5a34cc5c03165b125a57ec67a2b57142d736b2a6d1d38be996709b747440682ea046446156de1c95b571de79eb5484d0998f4939c327ab71238cf1a3b40f60719e51a9c1f3bb8dcc21dfb1097c8bb690adc29b46071079f76bf33f2a4b001106f6dfc6c897458af6d9e44d5d977c
                      else
                        0x141efc130d88cefca86bc0032c09fc7f7b2a6ad9a226dec915ca5d262cf5a9964bcad6f3f0aa27e51660614420e1004c0925343f1bc028a4974d20774d9c09978c0c3906e0dfb71811375d68d7d0d046cdc126a212f5b8a9de623900ed91de8c9e06a299ae61d803476a16f731a1a6bb4a456289e93057f31804685ab981b6d105ca94a4cfb073ce24165137787ac0b78e1ac97145f75adaf46c559331abb775f401e95ce5a1a5f6c9164d7590f9cb763221d06c6edbc640908c1ac
                else
                  if c < 3 then
                    if c < 1 then
                      0x8de7294747d10e3e3c10f6c0dd5b1d69accad6134986590242c064ef67e1aa610f5e59516a9f1a706d6535fd39153881024d24e8c5a8144e49005ea0da3e187652edc1027a7ade2f3ce0aee0432d7dd0242a1f388d13f0331e633695cf40ed7106988c2e89aba2b802684bdd70369b42fadfef7aaf23563a0f85427b20145b22bad732e2167dbc2d6930cb88d7e7a0d1c494a85fba21d9803449a10655334730ced62f3683166b4baf0aeca69c1ac0162751fdcf173db46444dc687
                    else
                      if c < 2 then
                        0x51a0198a92aa27c4e1e258c606f153a548ad2ea1aa01a0e4c0faab217d31d4100c0c4d936810b79676566014d6a3cce483aa0fe34ac6510e5eef4401d5c527b9141a73a9658f19dc01c21de91a9c00282e0c6d1ae32be37e8cd84a2c5a7ecc3252cb5c06ae1260c66c6cd770a33cf056cdc77183b2367b547f7cae620db248fc1a7f5062dcb8eec0a062ba54fbdf0f1de60d6a1a4e075204d30d984aa8ac36b01ee4c2215de2f684723e58025bc98d82eb2ce8f3a86356ce8ab74e7
                      else
                        0x6074cc1211cb0735b53e30fa7fa6bb5e40992573e866a8c9ccbbf670cc361a3a797b269bb4fe7bc6306c9ed5f696cd825f135611bda144c90110a0589d4cd16e6124ee5d7b90862f017f06ef7c2e7f4ede784d58e8374e768b2227a31cb8ce4746a83b96acb215f9fa4c0c4a3bc5c421d876d7b99778f7a329c2db8225c79b55681d56640a697a111c32512131d2b0512a1e39a95b0a1b6f18adca437b5c8b03bc77b956d55dfec39f7efbb6a6922d60cc4a48c401303156793c9c5
                  else
                    if c < 4 then
                      0xa03b8660fd335dbbc0117152234464cf1320e2661fce6a394d50735e2e97b4a60e30cd85e6e09756e7671c4b06bb0f32c4c0a0ba08ed799c2beb85a36b53e1375e852404cc34126cc903e69aa0f3729842bde6adad63e05dc788952ee4841ba2809536e1698b4308ef7529f0d2e283b04dc9ae632cb1eececc655da110951a27c43c52c28e666106baca6ad0f1dd2e60e6780f925bd4ba602f93c86be4f41109ee69d5aaad8d89dfaa61f81c1771c0f7d46d50508e0d05ba4eb0407
                    else
                      if c < 5 then
                        0x86a149b27578b2dd346eb1d158dd71a13e3086e82a2ec02cdb69b5e84c78a2d6572ee65817201da305b4933133e5d0a8de85a394537b3fc6019494e98ebb59f31709067ef70994f9e494218419555419684e358ed3bb2988f336dacf22cd0b63b446b6d02540ab4058dd906e364024ce600a47c13170c5a1ca44705a9d42986102b4e0a25fcb2e52a5417a05626cf56ac897e53517f4ea94cdabc6db733ef1402c09e56039593aa264b74cb824ccd87285692f252a461b08e6a192a
                      else
                        0xe61dde0a53ac0ac097aa67daf143c837c43117863b8b6a8f688e986959ee5288813611763604d02241e725d00056a351a4e82344cadd7b274a7b0c20f152c9d5a14b1cf848be93831b3096c5433181a313531d680ed4140454ac9ead457bc76e6d094c797e9ccd1df4082c5e7930fc64c540c4d1e3b47b34519691518404ec8724917a0727385a9edb6783b39f6397ef89295d9df02d5d84e90445770838316864efd93c3c423d08a86068eedad996befb5c26d7eb319625e8f458b
          else
            if b < 8 then
              if b < 7 then
                if c < 2 then
                  if c < 1 then
                    0xd4f416475b888bab55b0f2d9a462aadfaee1c564b27337c26b4924eb9b8b43381e0d10cf346252784e4e00406547935d01a7ee2f9ba6ab79992ad8968e249805bda1bec3cc8a71a3bacdcbc578e92e674d2ccb7aded135365e9daa0dbc5ab4795929a8db339f741a2177c3a0bea14323260f4f28c5ee685c3f8e4bc0a36b6f3dc254b872d743e44f71a2a64c2ed9075457740026b388cd0ba6a4fd65a7c059be0e33384722e5a3ced435e7e1f043c850f68ea57898fc02f1e69e851
                  else
                    0x87aae9bab2972a2dd1443d6d72d30a96db5cebb03a851ce2f2105af38943327c1e31f327c466e6ccd799ea1ab80d793b7011502ccca255132e58c8d908318c9c377c6c0a99dac3d827724fe5a5794270de35719d80ee59f1aab65202b9d861d0eba795a8054e434dd056d6b07872f16d20008f6ccf07b67c158253d6d2f6064ae2b591814c326f2f9ab77a087766090245567a279bf67167cf231aa5a8f1c5615c9a0046605c2618e717ac0a5e0d9774e4543248eb63b782578dbc1
                else
                  if c < 3 then
                    0xab97e31895a9858792a2b0e477bba029998d51c666d812cd85a364b21b00a83489045c05ab0e1d002c8a4bc5a04bbedfdd8e4dd3a2a86895910c91f9a3bc61a36205ef0a700e378960a1f5a64a18dfbea6520504dce76ea2bc3c423449a7571e05a3e0db10a866ebaa34c015dc520162e80c91a7692f29ab9d0d55ce801b700bcb7d5e5fb9355f00019ca9ab3989dc36d1fb6e3547c96a43564b3e2a1b103a54da96dd72b80cebe55f25fcf3a360444c1fdde6d31751202a5831864
                  else
                    if c < 4 then
                      0x8488af093c17ea4e4c7d03e50cca8664795652311dbd9092c1cbe56b5989219eb21d83864c2a19de9883adf6f7e037ce2003cbd2c1536fac0db0a29de53422a79b2545e9cb10917ce486d73564f7e71b205d119178dad5d15e564ce42614d54de9406ea0040a978d805222ba378e4dac8aca993b8155e0f0e6fc52062701dac987e0f465ac8bfb86902c224dc7e950477aa93a1cb7f76929cc193db1634a177302f1a6d5449d2376bda68c35234f0671cde39857929be501ccbbe6f
                    else
                      0xa972527537599364258ee38ce8e7db5a8ab092a0dec7205802719fbd8bf60b7e96a12c5184831d9a695ad3650795d0fce15a36bd65095543ea2b26f389c05b4c4a85e37e0abca46e1a7b3a26f2ad07b7694afae4d1f92c7b3df62bb6e31683b29a582d87c9a970f9b67f7c85e5b5ac54df39bb3accb910518f791cb8bdec9d542f0e95af9f6d2ecea03914f29f072580a67c6221109362ee031d61bad4e2d18c8df471ee432529b72f75169cb0074df502c65716a77b93281926874
              else
                if c < 2 then
                  if c < 1 then
                    0xbce9f7e97640544be53511eaf1b1962164769dbbee4e014ecb6ca2b2c3c72d550b971df1536d71d9b6cf22959ff2eba8d213e4192de70cd74a2b446b752b2e062546a2c4f5cd28c7c88de6811a4c09ea0a8ec12585a4f287b030312b2985bb5e2e0e991247d1cb6668464bc608be6fae3286505624f08311a5a45c907b506883752490504d36dff25c63af5b0a3b80c8d337917e646128ab03872d1eb6e58c8b8aac9acdfa3da0431acdf70e835b8c1f0eef97e23e5e493afc63269
                  else
                    0x67ecac0cef876e77bb12c7a9355eee235c72fad2c08403ba3051f6eaceea338f998b7e839dbceb11e017c5a12d16cc12425b1413de7272eef4673744f7f1e5c4c15d9098d9ec6c542b64081bd66ac689fb074fced6109802c6f0e52a53a3e1901f45942e5833e1acae10e76e2a79d2b27cdab2ac2df11d5f32516c33481b6f7f6aaae1e44764c85436b186082c533cef1cd4ed375a3d7905aecc3dbb311f61aa700549898b7c4d0dd5230deb4745d9f37a08b7a4fcbeb7806d41a5
                else
                  if c < 3 then
                    0x85f12e7f9d9fcf037b78f54e60b1e40391e0e8110ca8357c2970b570c41e68ec075e2a8de60984b16b61cd0cd72c424d75f6773c3b173e8776cd5487767ec67512ea6278b5ee0900a336ee64007549e431246abc176bceafa527820396426108468089179c9d6f34d859839dcdfd1f72e3cdb07bdacd6dec1d61f5aa8e9c667c50491e04b098a30091d99412efc6494a05098edbc8d0a4ead09268387a4dc777bd003863279124f54cacd88a85f7a647efd4992d29a330e4c13bc22
                  else
                    0xd20cf3325736669bb7168e079f59edaa25a5353a48a03ca78ab471e707f23af1c32e3038b084c0a743b4c1527164388c1a37ef0a9db9966c7407892b9dc61d78fe5524e632c68b5e22ed5ee31388dda037776898889c0f1435c719f741de81c3d8c9a0eb8770e3ce66f1d61812b8b26b2d31476770c01b2b1767221938fcadfa4f0e21fb6b81382787346b76f1d9a8a8d1d1f55523ee8d476ce34dd3ea6ccaed77cd12a4e7148322bf4557d351172bb14e214a34498bae65f94f872
            else
              if b < 9 then
                if c < 1 then
                  0x5bc34b0991a34ca21a2c298d2a7d5f1aae596c20e7ad0147bf850a79d59d7e46437561ab596b51f0b1346fc45e0cde2cabbe221a530991d9e2362c749621d90d0689a814df041ed75ceee401720a88c0f1b45db1bac6ab62f733cb36934b046cad57faabad53d4c835de0a985ec55ea63c41e8d21ce61cf6a82613a986ac096ed14160dadf3bdeed67128a5634f38c44950ab0e04138b514ef0bc9a84609736b475600486a70d5d817aa29c2dc2856076c91508c2914cd70fca80a3
                else
                  if c < 2 then
                    0x3e4e2a4b605b2e4d8122159a124a188678901c42eb8c2d10cc228e389536ce68775cdb8e02d1276efc030f4e2d211705577644ace3f882969b9deea4aa9045822134bcd6f3cab5cd8df26b2089cde9c70943ac4e5e5a934b6c7555b4cf1714d101b019148c17c0ba25d67ce013614119bb7c3b3652b887e1eb2c579c124aa2e5845712d484f0bc146dda7c182ded53f86bba8bdba663c3753af035ea5c57939c034106a8058d04e40ab670a2dde95a52a6b28e882fb4f5b084c0ba7
                  else
                    0xa5b8f7f083f3780af48e71e49c97b1e22972353c929ce72d01689568bdf3b33b25aa8057c1fc40c868c40b83ba3dc51728639e187109ce118d8a1541e91aa0d39bcf4601f37441d15101cb6e6e4a0eed80d729b6804f020f6ccfc439179e2857a6c4e2e72c779e2212373971ce43cc9356eed567df7e28744640f653380e032021ab31804cb8ab7d0c6075ad739e9cc30846fbb276afd20ad7a9b77c95fcdd5125a8be37c0d23421586e76cf99e01e8cb0897400d07b7b554c4fa02
              else
                if b < 10 then
                  if c < 1 then
                    0xf14020706b91cc8c51133c2d8b234fb68554ee0e2332c84843a50e05fc008c0aa24a9672a6fc201519007c85b1de1315f112c2922ccc8ee18aeba85e9ef1b79c8c0cd8584190a560c194590769f4a20aa24006ac31468bad241ade773a99da6e54534aa0763bb0d67bbfb8e81ee6d0a3b9732761586520c0dc41f8dede4752a50c50cd9bd5979297b1641c22085745196d16fc5b8bed939954ae781bf1eb3746933ce0995f969d09f0c28b9146f85362ce126df35fa2395b554eaa2
                  else
                    0x33530d4d080ed35e6c303da6e5031538ee022d7dedd4bd57cd18735846295a44ddefa4e340bc6250899654d69225cc4bb233215389fc6dba1289f427ac4b943b3d4a9a498009bf11f243205dd96634e4c4d96d1dd93229743945630e160200eb48c12452a7cc0c258f6ca486e00762434cb1a8012f8cd12540cb0f6eba7834218805a34d34a2c28b63fb489e6c2f0c26aa6dd02a591969f22bc3b743c6e8596b3e2e0904e26050197807e6c567c395351caf873994f6ac4c34e858d
                else
                  0x14c7c41f54160d5851f573b819d095f1009cd6c4dd57b3c8537fac92595ae0bdc45d2799e002e81d4a17d7ee5161647d7a0ec793c313a590584f1941f9e923980b53833ec170114a74797144ce3c2233646d62134431b4bbdcab2e25fdc987aaf63b77682b21f3954de238ede2a6651fd5b6f02e860f400a8890ee3ccb77c0ec76acd79f25e588471998888cc9ec03b0b3c20e223183b2b5d680025c2bda53b7351e60c8e5b47e635e0f85ce06089824a3995f7f063e1798826073
        else
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0x4b16b8611489943a6d4ea32d2073dbdcb7a376e1c02149f7e2f9409313c2c5c41a9a0607570cf20b745e1ce1a8e5232c8b43e3ee3bf70fc74a1a35158655ae1b606c22b3c8166eeae205683eb46e3e64210c4808d5eab9ea2224ab3e1f123c1d09adc5e40166826a552af15848ae7042ab1665c9c39c44963cdbb6662b75c0e2a7091a77c224fb11da01126681c13cef643c36a6646e4d391ac0c3db244d39706c54302ae1720044d5b6a11bc19a9faea6aacdef9a1a1c1c86cfa8a
                    else
                      0x5a6b8f0e188745e4a316b96f017ee0d09dd06341468fc79d5f882450d818b633f284c287d310adbb20e86c2a4e615a81c4e873158555c03ecc480e56c6940f68e7b315c2875ba42a9e5ae787811beeadef4ac155875e8a0204623282ebb38e3950e5a75af49de216247802e7b040eb9ddd1064ce9940051ab923f859edcac7c21496e4b3242568e292acb87e62de2784aa3835ddd5b1167821f0207423691e229581a78a6697821f2949fb26ce759eb3e9ba7ddbf141628f61cd0a4
                  else
                    if c < 3 then
                      0xeaf4666f41192e96281a156c82803343347304a446093eba93b251dcca613fa9d0e3408cc6d9e5b9996868c7bce9ac1178acfa98d825713050c39a77b339403e75ce86899e2b31bb413004c1ee934f2715e534910c31cdedbce88597cf75c6720a5d1d7d6ec5e5a6f64f3bba1de2899679e8ddc8b0c46f30a95af7a06b073c8770befdbbe3902abe60b97f10cb4a620265525395c11d89211b229d0816765aa65a40b1ba09e60049bef7f9922ad1d0aa30e0c29db0394e8293b509c
                    else
                      if c < 4 then
                        0x7f2be68b3d1a454e5ac04644d0ea85216a5be92e40392eea82906b2935e7b718c31395a64e3b4f442e52551090781050727616a24e674cb6d4b30825602bf7bc5a404dcd737426fbefc06dbd98790884449173a66067c705cae8b39e7a3727160e6dc009fb289bbc84e0fed63aeb6397b69957a69698a490ec0d040815ebc957ab5a3351de6d8993808151c3bbaa868fdcc3a42d10612700ef17457656491e0d50ddea8bee773db7ace34b6a3e6b8bb61e67b50dd7791a31ab2a1af
                      else
                        0xc0a69ba8d69678823201184ccd6ed262826644e18256d0a9cbc2162446f3205233b919430b27419992aba35ab55bcb92bb8491f13403390bf20bcd91b2087072ad39c5a5f6df8821a4d4824dcdd49e5bebcc97e7eb787b4f17de637d039f42dc5e5addc6d8246d3c7ae04df605f927d2e9d78cb7479d04a321c8aa5fab8faa03617bb5927033f0db09f04d89cdb8a73937a3831ba4b8985ba98e5d9dc4aa64479113d7037226ec82cd8de9618ef7688af7cd90d895ed8e4e4f23d9a
                else
                  if c < 7 then
                    if c < 6 then
                      0x161696efc4dc1780ab0082dc34637b41b2278e98e3bf69c8a229846174625c55096dc7b8a65adf6d4ed95087dcd04ccbadcd435c882cb748a023ccc2df2a527c4bf5253259822b5ad2b61d6f258cba98d950827c12cd433009084f1644405e6624d74bb18e18bac4e9f213db5a0ec44db3f4d69ab6b0bf202c30c520c34d09f7e8d0ebb9aacf09ce2acebdb879a68c9c2d789e95078fa8292035390f400de4285947890b2049a32c68beac69958d3e9e616ef22ce298c78d9300460
                    else
                      0x81f59446186a0e16b1307adc9e2b606cc06c62cc9f86f85e7f71530c61b44f4dc7e183d73b4dc0498c4d4ee762da951dd5af01b7b55e4df6ae2f1643c502501141f7ef90778d22a9c2fb25aa3a145a5d1fe0c4431054b967b01089f79814e7a4b1b4ee15f6e39183514f4794a76208bd9330ef168201b7ebd896f12f5332b0499546daa659bedc66754b082ce580bb072052902f2d9bb796d22b24b526ec139463ec9d67c74a39fb6149508d97949fb634dec5bcb9b7c454875cbb1
                  else
                    if c < 8 then
                      0xc1bbaad8431b1698fa998f0a99da1465c2999b8481e897634ce4e5594cf5be4a2ea0f574e53772b30cb179eb0dec7a2f957998103cf18a63218ec2a49338b931fdd408e1148ac76668ab5c4f135550ea353ce3652d923b5bb7ce88f3273150a7d98f1da74b3ccdab32ca9c980dee57bae5655c54f0d6e963535cde9554475bc815d1dec66c294189c817ba29b64bb6d0930f132330e2408b7234b289ee4692f2f732c10aeb5875204b424874c7e75f70332d1d03afb5ae7e4baf1d2
                    else
                      if c < 9 then
                        0x4bcb451b0cb7e475d3ddd3e8ee3468c8b85c6e1e3265ef1a6035854742cf846e1c328482148a5cf30ef6abbd6c6b29688cf498789e28df37b57d78923b50684020aacd630c03831a100ba1a6fcd66ed94c3d549baf24a82ae4210951af8920a50a8a8cc08a49e8ecd354d052e656bc4a0ddcbb68f347c3853efad495f6d6c63b7164060cb84e7418ea60ed4a65aa82afc010911e27b853bdb6c76c8b520d82c7b4301580829f26424236bad1a1708707e743cf320ed2c17797bc571
                      else
                        0x142836d8cbcad09c0ccd12e5a79bf97d43601c72f4c36dc39762fb5606d02b7cb1661c6febbd18260348ba01e2c33d93a8554d3217a7623f3a3448ed67b1e98efc0b5f4d31c801fbd749a4af476f2fcdb5790e14991849235815e0fa22c4510e49cdd182121c39aca4881630eaf4cfedab4f5821b8e59c99ce219e5dc60c5608f54fa9cba763345c432e7bb3e5cc778d4ba1686ca2d826436b3aeaca62e18638982ebe5b32e592b85c200dbd6c64bef0aa16346222340dd6fa31142
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x11148f3db06e281562c0b4a266df03758daa1e32a08d940bc361b2e40de6a4c1c197121acef463e814f925a4a6f13cc344611dee51a9d51bb669600b9022e004a82450333c847a9564b0595a995e04d65402bb90129e9278c90acba500e8f7f1e407150462771671633773bb507241ae371d72bcb5886190a47a795294f89d72a40626a4087904ef9bc7b25c7766fc368e05809d2d0dc79821e525c2d359cfb38bd7710a9149ec01c71609894c368c48306e616d5abe70d5d9cab2b
                    else
                      0x41d5274883873b25984d92e3e692558089ebbd790920b1158f976704a7509cf55fd9df2252e0828ec0f88db2ea676ed2b95a47ce1925648572e260375b1c11e82784420a4791f1233040d051982dddc49240572eb747433ca754a2cac09240448bb88987c7ea903a19a9c182e11c0337a174a24d51d431c804083823b2d87c564e4f92076dd84aa98e8202a9da9facb36f80d0c47371168c56262b40646b0566becb7369f1f3684dee9165b1fc6e3d8e035167218f46002fa47bae4
                  else
                    if c < 3 then
                      0x8712fc9d033c0a1b0f56c7e3d1d7e9634cce131db934493231a64c31a7765c322ac9c488d6c765a0bab5ef861ed72e3150f5624d9521867df027c910bc6ddc5f737699d679d57178592e5707c1535fa1b45877ac503dec015ac03a28c0a047456719982a3a0d9444508b1c95a555824a2815855b4a84ee8c780194c66beea0353aeca24d73c8f02d2158983bc87636cede087a9f904e41614a569298a8e3dfea4a14b25dcb65c761182c4bd29498298068044077356ae8280e26601
                    else
                      0xaf8582a11c4356b6342f07f1a810884f290dedde4d2d7b09862c4a4c33f0b844277efe3378047b032934a6d16bb168b9438a9142151bcf6e99a4e134e8e168c20c28f07db1ef4a91cc0cb556039336e5b994db1f12e645284b47302018d5907647754d568a253ac0223d2862eef8033c6cc9863f346eb8b70f6ad1a2e73c831304b82695573395906df0af3ad4282eb1912055409df8f20b46230b8f5ac65e8852f69b18cd9f94e23a6164b99ab53c6e2c02fec3b9534de376a05ec
                else
                  if c < 6 then
                    if c < 5 then
                      0x5224aa5c9aed2f548e87b5b30c5617b568a220b9d08c4c77a71a6c2c3717187dc186bdb9c60ca7114a97eede4e49718eb5f5f78cb4d40cbd00f35b102b25578488ee1dc2af3a3236271cc56351d5b92b6ceaf9610dd66557cdb0a3a9241c97cee8a42ad8df345d680324d11bcdd62cd868064b0a996fc21820a47015d806a14d2f358eb03a3279e6f420cc17489f6c9688a9dace5388917cf1cb7c9315d020b96778f15e9f8196b324237aa927c74d04b291ed49cfadd1d031a3531
                    else
                      0xe062746266ef66f8c9b4391cb05b1865770283725954f17872bd6f991312c4131d49b3b3cd28860419896b0e077e446ee5d9d50021f4bab49fe631039c8a92514b6fca9e5cba2acc489020b7336d6666f25e2a410d4d88070b5d4c95d97063b50c29fc0e41e96838ddbe0835dea58f5d5454127ce467815a2670d4506a4b0d8ce4d97f085a4235b57419ec3bea261c2a2d42ad9b29cf09971d80aac6ece95042d80040579f3d2625db8159124944545d0dabab73769bca5d28127de
                  else
                    if c < 7 then
                      0x37ae55576504790682392e765008e8e084e90f62e97fb1435ce0d67cf477917930b6f965e00aa530f0a4e571f5d399f87511830d5ed5c39a01d893b200e329b28d715af4e49ca6a241273a9e09d83dc092229829055624750ad8dd4c106c403c1e76cdd88be0da764063565b31e83793140d8ddb18d805c4be57cc08ce5951f322a6c836cb181c7d2afb68a8fb1b05ab51f9870ee502ec4e6929708377c6633fbbb16dea0eeb04f52cfd4c531b7bc17c9db4396f36fd56f093bc44d
                    else
                      if c < 8 then
                        0xe1f01959f450baf9339f974a858eb2ac2f1cdc54002d17b45bbe07edc130243383ced95ca514148aa598c02961a5446d3c7959ed5028bf1b6b7d2a590d5659594884205928ad5d71858a7b68ee4b62aae0d33e61c8c660540bdd9baf260bc76c88cd85b698cd465c1892067331f891e41b96b694bb78930da01c6e32c1d7d8cdf83e8d13e1aac4d1b5a7cb76f5a9cae7ed10d9255c27161b2dab4d4de3b3e38adec0ca56aa2b8d54a27b4524c06bce63e3c2709188f856c638cd72c
                      else
                        0x99a55f39188e1f274e94ad9cbfc58179dd0c4740a654a1f8a8b05add3b811996a05dcea8cc39f7edb97704b592d6080e8564c1118098e0ae0d4a0ab7c001947bba44ab6967e6ad117ef74709c287a1829225b027a1222a462e80da372f4ce19101f09f151de78fa49c63b4fce167b58fc42b446b5bb942934148af127e97145c205d491cc73b4334db116471c9c7241361ad727a9c62ce2bf972115b47788348a369bf93bc67836a264354d23853e7670b823076be7e9cb09aae0ee
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x4f3563fa70f35d0448f3d783b59920d766f19797515809fa8ab33d11e2864db7bc0c0d83e6554e9b0c1b667900b6382bcb094a64f295a80df0cf096d5e054ea7af938ba92c0df22de6aeabef56874aa322b98c4b190f5d6bc7130d4495cc5e79f44790db59ac08717d98f2451650a04c21f2953ab35a996ed6ae475e1a798eed363070bb0179cdc32b839d8934cddb5d8764e1eb7c65266d89d812520ea105fb29abbc0733232c200fe79a2dbe68edbb4882b443a114bab72117b1
                    else
                      0x6e75b115b5388345c6e4e154d3425b90ab5ab77410c3dac4d69c81f7c2cab465ed24bc86e85600c5c14e872da091bec401072abc225bb5914b60808ed35b9bfbbc4b47b36b1779ade40cc763798c0a9c437a1ac2fc8d197408aa040e8972ae1183bfa862e30c2ed34a6913ca6cd659689fae3c1d77546dde439b2bb32626c7c4a399a9896de604474a3d09eaa6c54676bc05f6b8e0c31283651434d1fa52aa397f5c72d8b86391f92866ed9556eb11ee79f0f1e2038d67286da4a2
                  else
                    if c < 3 then
                      0xaa81c4974627e4558824b20e65fc241858686a86f14321af2d18d04576ab831d1740937be5fee1684e37c248e11b9a76ab41e49b8e8fe5b3826c5586e2fae98305f65e5b7600c1f90e8738892271a3605be6f48315bb6a7e10b5335e55e72010ce117b7a96605baeed2c51e823af25589743348552b8c095436927d4d37382fb2b56dee596234fbba02220a9a855529d4a3e70c262269d4543a09a727d7c1e28dca2580b5c284d3305d4668c91dd4b6b84cdf76b9c88dbcf70a5765
                    else
                      0xaea3927244637d9c7881a0dd67bc94ed32297e2d9330ba89ced458386b8196f591e8942196085a2d326018c9f38720ea79f3579f4b4fdc75ac841a4289e5f1a2a5a6bb1596c4e543ae43896548e046187b413ed2f19621cf9bdc6cff281ba9cd1232b8cd2e7b7799425c2cd6a697b52b48ee9a4632e9867c68d0a92799ebcf50e63f6ba27c7ae696947570df31b5eea671517c10d61644528d4f190c831e618bb04431d5fa4db6a514156ebbc25981100012bdf26c5636793696875
                else
                  if c < 6 then
                    if c < 5 then
                      0x29894041c9310d5cd32ac2f23f1b4be0c04118738602a3e04eb4ed22041a12d4e6e635925373c911c81a377e6879e9a911bb4a6e19a06c7d16e98b6e370f2f15021c6333c30f694366f222245dc204ba549a5823d14368bcbb9b6aa945dbcd7c4372104f96bc1f89cfb00dc45ba84e0132d14c4cce766735b5f9514e2a20414b632ec52147566ec807115e778688b4cbeafb79817cb59c1bb6d1d01c8e971f3801a34fae3b6ba4462470292eeb9e7f68d4308cab6cad3a9a790d3b9
                    else
                      0x3511c35ce4c26e1cb207a3081ef3dba7a7716ca1d861c7b92880afaf016d763698cf248909e50a24269ee641510bbc5beb06b81455c31b20b1aa7f11a031938535ba398cbc9d59b3410d99b4ce432a110b5a3799838a1652fcd5dc5ef75c89d849aaac4b42118293e7613cb0ec47fa50868bbe08888c1f36eb44ca5d602c66d3ab3d50f84858035d59aed639f88d1b79c0f9101eebcd1453e4c1e03880c2bb0f20e2884833ce4d1e8af135bfb8372ae40670f712db22fb5c4bc13da
                  else
                    if c < 7 then
                      0xb50103e8db1b06c63a5a0374e3860bb53a0aea56e60080f0c8a6dbe62644b1452998c0868421d24f2c07233c4509121bd1785ce6f95921569d11b48e0aa0189e3269416ddeaa439ac434eadcd3f2d015d275d2a339692da2584b7a10bc8642e6028250df251c61b89b53cb634cd120d11c57863d98472369d371907ad47418159531f3082108af3eb7d499ed9513377c10b079aebc4bf142a5a76f3c51aec8986e730fc7e59f271e3ace85c43770bcd3e1a501efb9136a2eee065a6
                    else
                      0xb480b861d551a8c10d07317d2f62416341861f9943947b7cf96c7389ec364046cee5e790ef57424551395dd436672c08f009a6568517d774974d3631e4c5553cdb57c25719690a30b4742a0145110a8f7ec32b769247498b2ab91f25ad314c619a1cda94cd4bb6ac6943ec259953a3dc2242fb19f75b0c7b739ba27555ab300dc64183862debce77b9d04bb17f181530561a5847ce56b6ab4d74c4cd0555e929b2c20ebae094538e01d71f259b0101227dc61d23b6b3baac10775d
              else
                if b < 4 then
                  if c < 3 then
                    if c < 1 then
                      0x199b57d5cae48493a28948d58da054d4591a914bb7443636be8bd6eb24f27a28f1e24cc71b239deb3369311056ce5c8259a38e41bb10aa2dca51525d29b201baf01d5036e423b70c2aead0eb89776036dedea6fa321d63bd651c2bb15744e4156450641785227542cda2a6f6b116a91307c76f5a2ed0f2bc4042d47d723c15dc6086040173706de8b7dc0f09b45e1d2ab95b25eb42c09871c2c998377a0049b9deefccbda52d01fc831a289dc115b5d4a205472936c6017dd1cc7a6
                    else
                      if c < 2 then
                        0xedf6167ea174edd951d1c1b28387da929433c816abf2bacd55aaeecb50902ab5c30215acf288494f9bc7046d772a381e50db4c86b245a4766be69ddc8627ab5370409b1d447321c36675733a93c916a068d731f7526b78395346c0d862142c4f171bd354612fae41db6331f03d8989dd887cce2a7b563c9e0cfed9afc3e6b75759a682f13b34a1347c0daaec082886e03d2c83445d86835b0058b3e2c64e2e48edfc13894cddb25b0914f20541e435e7c1b502417a37471c29b9b76
                      else
                        0x749e80230e18887e509c22b652bd1c1681cd7d810cf2d589a38d0bbaf15ed6da9218bb3b3176ecc9f56b0f1294cc37b9ceccdd1898832de34944ac54d1ec36ea3ced6178814faa2ee372aedcce279cb3cfaa38274a87cb683e45577c3c214807765897e5d29febae890552e63c9a2e1c98f3b717ddbf075b7608a429730a9bb788d8468c07874644267b945789c193d75dbedd8356cf2cc1e64d700606990d0345727fa6236296ec796a851132660b944645b12d2e5187eef776e13
                  else
                    if c < 5 then
                      if c < 4 then
                        0x59bb2a402912e1f799c4148f0cc4c45cd68cd1a638018cd0ae7afad24c40e2a1ea977075526b231d7aa3ec6edb4717ce9bc78e6f7a2a49d520eaba575195b1e21c793d3ed703376e6e277396fad7c86972d35b5219625465c89870ba3a6e5777619bb34069877443f1833dd59c5305ceaec15e0a8c36c309eed7e786a15430d0378fb3e344b44a0ded39d68e1531d4bb6d1bc45aaa781bc75d7c4e91dd867a2903b8292c6c0dc38e3282ad963022eb6bc81e88d0be49ce98304179f
                      else
                        0xa23de1b8703b037cade145008e944592ebb263339b35201d545430ad73a143388414d03b4f5a5ba92ab6e8f8decfb91b7c4ef4160dd7862cc8b0e2dbe6d0b7d5b0acabbba1dd82dbe56e520e02a0ed49846b075096a7429bc332dd250f01c28353c20de7124191c4bc348110109288e97d5488b36b009915ca8223109034d0c1c552e907285e4c8f1de17d12dd3b86b1a75817b8f90d79f5f1622298af7048973f2c259d36b20cd97df12932785a15605c6cfdd94e3ce1c047f2830
                    else
                      if c < 6 then
                        0x4b1d4fe76ced8287ebd2db0588bea924fb5992c778dd43c83c1858e4555ace14b70bb32c1dd7f22db5b28162839c52b3ca6852ced04b02df18d919d5e108d7c37731aae6cb5c9a2a80da5fbba62184bf01712be92ea19dd80a3b46a2bb5ba3c7126ce7ed095dc1e4b9d359fad6359078529fccb7e372fce056a4b9a3a4e7855354d180ec93a555b6a16d3eb622f101c0768ce8e0fdae54b6da7c28e5c793129c67e9d6540b3d4caca1d10b262449d12e660e7274dc6e3c2dc1fc9de
                      else
                        0x3dc982b94c4a46594498861688e361df94b6b2851818ee1d116d906e69b349e3190e0ad96d6acd45b28e2de63b4fb3a7a5e641720d9f3a756e607131b07c6285e0c06f8debd6e0a7296e1b685cce1a714344ee40e704d4eb97919663f21e36867a63b9316839d368cccfbba7094ea7ecaaac04843bc40a7509497c4995f223864096230f1baca5649ecdd57bed2089a92cd81e59e123055d36a8d21d21c50368feac33556cd8db5c61e8937307888ee4894a852ae3169b38f544457
                else
                  if c < 3 then
                    if c < 1 then
                      0x8bc621a9844665df18e174284c3a0e041a07ecdcf30a81cf89d0e4b8e8cb3d664115a4a2b2418242e95328bdc38b595cc9b578eefa83f068db8a49da3d80608246579ee1d50d81df19d5ee0f0c589788ba11cb5781b353cd18544dfd8d06688c128e910ecbb74ecb3a13a88cc07d008ac2c4824969df1d1a041aa54937c52ad698e5c15b488a1984dc00c1b2e396d2f2d5834d5dacc81b7f003c750b0608655a87d491e8cab4c3f20c7272c727799679c8693a4232d30e55c52e6f9
                    else
                      if c < 2 then
                        0x94e14dc1aa196dd9d86a8008a2b72b5ea79f0645504cfb9163a5e5e6b9b7de0cee2745c4e63a313284af23cbd86de1d698ed006afbb5f2e2694f701349a3334e131c8698a212228191e7779383826692b6581606aa4d371228d95401ec8e1cdfdf0b7124bba482d43097728923a3415878bb6eb9041665b3e31b117f395cdd4b714ede59daa9d590cad9a302437dc34b148ed51bc8234488e27f952500390dbde3d4a08c249dc766696b58a4a509024bf4511282eea08f56124c1ed
                      else
                        0x9bbda4e06d89dc122f617e9cefa1eac1ee832c75b56cae0e7ce8df0584b0bdc5de3b81f7973e54be8b9ebdeb758e6c32d6f5ecaa86f7c0e3aa486ae458ce018f6ea55ecc50a886651f52b6c6d2201fc770d9da8779c326ba9dbbe2595ec3b70040906a30713b47456ec091ca9769e19d8951b91ca23170c901f9c5033f256b7594439d154db20dea2ba100769e0004b1d1a7c802cc0264b4f93182529e2183ae27e66a4902eb1abc908ec4a6a4d2d55cc4f1ace104dbd39e58133c0
                  else
                    if c < 4 then
                      0x95f395d9056f2339402dbbd83c1287e311c1127e8315a843454ee8df24e5be016d4e21d12e8083d098733dc05a62b27972a1120a1e5d016eed1ae3f495f26a1b945425a5ea3632b3bcf13590b449af601610ca579f3ea73e010bd5bd5079e4096c3281d7ae11ccf66c1df8522e621340c028e6d46c1f89343875b8ef65616f8ee632388625d13c5cd1c0367d5d7b854488d1f25b90cf136f0ed83015e73a6fcb9656bc22fca320b33d5e871a8ae89953828135a02e4bc0e621b9ed1
                    else
                      if c < 5 then
                        0x37cadcd526b8d5595c24db78c61c1e9f6a46ee612929425e95e7b466583a67852f6f583af3c4f2a7634470f5a683a484a8cc658957d2af04ab04f8b2b0f96165e776a77a80512d36d550e9e1bee059cde1714ca3aaf10c033a46eb14a76948a1e2e77024649a31c506cc81d6d4ddfc690a0bd1847943ba8e80e32a7999a915e88481328ec8e8efa82e1f8e7214ae990c5b5034bc972d77be3219570a7a3319f2f35bc4fb2e616cf4b6c9ef176de74923ca26181122fce2c4c0c85cb
                      else
                        0x7e955fc40a89f0c83a9b449ebe4f0f85e8d2733a021149e39d2729b32aa660052f616ee4538599d9076678ae1ad56b277ab54c2bb835686b0437102e70b329998772b48db579319ae2134ee34df85aae2c530ab028fba21fb3236a80eff3acd6babd2b0446dbe68a267ba7559c84bb359cc53f41fc9a938e5d83e446bdf9bc27383f5b0200497442f6439e89fb4b0f0642392e8b30449111a365c1246bb7ae8ec22891a3bc08657485821fd9ecd20ccf06d349d75f428751de19e05
          else
            if b < 7 then
              if b < 6 then
                if c < 2 then
                  if c < 1 then
                    0xbf00db28dd715d5a2417273779ed26e58a0a896e31e27e8a5f569cb2d87885eb120f4d1dc9fc9e60798494d19836bf125b7f04db5874ec3772a8d5f6548c07204ca3f2b22914f41916cd8502fc4b56b9a5740d08ed2bac717b1b7ce64f09513b05a56212456b37c31ce777175041a3b8692675e558104bd200a7d58d0180b2a762f0568e08244da330546d19559e986ac42e3342ce173f701e5ea63a74744206e5e8ea031727717b298785a428f785a74cd418df45b24817022cda9
                  else
                    0xb405b336d5a320403bc1620aba5e5163105e06f9095354f7caa537c311c11b9e7a15f74e40f1f3cec36b847a035169abaa932999e67985590322826be3a0138e6a51327d4d48fb96e1aeec3f0440efa18aa20758017e9d20466ba3958a52bb92e005d954d554ddf23bd9f25fb5a644a42ab21eb38c5358ae99068cba4be1f02ae7a5aae7958dea52c54cd57a337c094dc4402ddc052eda8365e72e55c51e641864a2b82264cdf5121faf0fe192363d2e3664e2ed648d5ca0ebe4c62
                else
                  if c < 3 then
                    0x374c2615e18069cac0ba93756ad21b1b9e6a4654edea5584af029b028b428cd37a851e1ba5ec9382778b91cf27471ba18d543a30b9a73cc6585b99f31c8e5f7a346e4aea89de9616521003ce7ca50a1ec9b2d8fb1d989cd02aed87a9aa30476fb5e4c69aa734a50e4bf20014111472d431df07ca02f071b751705792299c7a86d36ae8a158e1fcd17a6b022dd7c9b5afa9ab160ea3ae1e43a4ecaec171339bad27caa9e6502216e219e5b0e48aee7c07a4224e23e0b8eef0b1a8e98
                  else
                    if c < 4 then
                      0xad86d12de87856d1a9612a9108548f75e7a27a72a270472b1b36891e259330c201a315c7070957a5347548e5aa0c2a31ec5ba453261d82a6a304fb77ea46efcde38a276ddaef204cc87436b55b91426b2923941e1405d20a91497a094092fb8c28e0790dbe767696f7dc7a14470095088e1f964be7298c2cbec7f57464c15a38d40399209725480df491904c2248716d1e14358c67272d1b297bcd1842ecdfc434bb814b4c89a61b5c8d337f5285c52723cf4ae765f1ccda3163785
                    else
                      0x7df48708f3a9381d0f1fb76ec704f2bd70998c3a6fa9e23534ce84327a5abfbdd4340e83ea19d20320357e8087aea3a256ba0fb6faed56757081094bc9fe19101ce4b97b5db50832b0e3156738362c8e128b4e1b9d94f239168e51cc89eaae09d2d440aa307b931acc8c46a3b5a60393a50ae6b9af73985c69bc1560ab799b72b8631578cee202b125a83e5747432254ae1074c34ece9972a943608392c2a858579b88e0de12bd53863cb12b139fc3b7f969896f8532ce584d41077
              else
                if c < 2 then
                  if c < 1 then
                    0x35d26c111a11485e2b1ccd17e65f2a495acf28e804a2e2178178d7a5359b0c6787068ab7ab6cede60595d5941759592f44c41fb0862c054882159dd34080583efa41dd310dddc6dc532cf51523dd022a514617368da037e71e5496054dc27623d1ed490b00d42d7b73f3bbe70544543d9239d9ef2c6f32e0b5d60b0c4a2631ab707c4e5835c43a4424ebdda037e551e4ca9662a87f0b2e3d28c2ee81bb6049b1051a2e6aa1126e03562744a309755ee9f89d82af78c5976127cb82e
                  else
                    0x8e1175458e647250486292566d338a4325a3e4983179c8512cd0e18b4291963a54ba6a695afaf4230c9f2c8e4f10f4817afe2592c4cb2dd6416a3f23ecf1188f1206d73598a9f6eedb2861b49dd5a6a765d6436817a5031a5c1274354742859fa084af36cb73906d415889ca448bd338fce030de308f339d3e10e45ba8906ce4b680791f8f85d15aee6146f07bda6d706c7c253265ab08a865776374b51bc23db84d767af84b0672a8fbecccc510e5f7442dca4c920af305e9279c0
                else
                  if c < 3 then
                    0xf9bf9573ec04615348326b0d553b88711206f8e629f72b7ef6b39c88b32eb7ea4ee83df175498ce834026a5f794507415f83a80f48bab17413228b08b31e769a62901b791593b4b57c91688cc57c37df51b8f055fa1c4d5f727cd248f01e4943514563c35b7161e4339f0149fa313cb3c9cd0328884de5cad602a175669d4fca28aa95e9977017606113fc25a4d11e7b07d5643bb1e50650e6dd314546ad0631a4e09020abe62f9279abb64734a5c28f5dc50cb8db3518cdd49f26
                  else
                    0x3216d8ed2e3a359cc8a1e94f4b9da37905a7837ced2311230a36cef26d76c79703ca04172a71aa60dc6470e3de3646d1695dd267c6f79f3539e0c964c10261a1d6e420a6e4621372c059b3a605e638bf3425b04b5d7ca975bbd444608c4dee182871868e85c820c88de29553af088345303b7902750417bcd75263273d6249e969e552112698f9b005cac6a2c253c160e09231ccb8cde0d195f1f630b22bc786979fa015b82a9e7570da394afcc4ac89b991b4d135e3b38fb1d7b89
            else
              if b < 8 then
                if c < 1 then
                  0x10587b36042e16dd334b02e0815c32a7362704cb38e1f525f2c4cb0b46429f0825b8ff25e07dafbb9729936ed69495541c52b24d23814340fcb825f65f208f124a453f6650bba8693f5de396a476468721726cc622b048a409a6a512adf0bd75007373a994adc4a19f14c801c2f51cf07e8b7563e7f0502820a861ed05ee8a3f1384533855962194ab13c89054f318deefcaf460362b286adb4fbed92730ca4e2d0e2b496e1ac2ab3f75b37d5c9ea4959e42beaeb12814965ac0b0c
                else
                  if c < 2 then
                    0xe4d6050ea838ece8b176314f0d68ce9dbf2db5acd34eff33b8d1e2e5b22021449b015625d89f3466871ebec54c656eed36107016ecf2a6f02c887a603075cb36eb703553d9c6c74e0f16eda8d171eaac41e035193381a4d34316c3a8c17f9c079b8dba08008f6369213c8732e3b58538dcb6d8844b1b5ee7779768cf7a24d259108448b91e057450e71af2252eb6b021c5905e2564446e774ac69aa9e0808bd564bc83b58fba58519c6446a8751e50e1e9377db53543313840dd4ac
                  else
                    0xab738ca0d4a71949332b1b6abed98dcfcace7d4be00c07d006821251eade605715238cc9083c9caabafa1d98884446918f111fecec721ba8ed675b6f4372b3b2d2692b58308e93dee72334e7458a6b4da02f494441952ad34ce68ac68af31a6f73092c3494a58e2cf98b52f9731757e2d3aeb0007883a0c4efb61ddaa02d7434e64f73840c724ccd063cdc8b250e719769f84f3c955ad112b49a500f9090f25b0e0890110ab44dc2991989d60cc742e9f4deaa82a640d0ea988d2da
              else
                if b < 9 then
                  if c < 1 then
                    0xe51311d13eb540e4c32924932a8b71ca53e82dba541851915653d499378c5d86534fc5115796e32727a0af41abc16d643ac5153ef7306d55bc4e663c1b75a7c5bec34cd21a1c9a1d8b326eb4b04bbb4c7c375a35af9502999b2db5c986547808444da3cd91b75cc4b77b51c18892fbe99d32dd6b205a52aeca5390b008186cc161e6cdf4b387cf6a12a2b4eec5351b5f18c6000616198b96f2997f266437b9aa5a11d7cadca1aae02f849d17b61b416505ed5ac0ac818e62dd789e2
                  else
                    0xd0ceeb34aab872c5f25662372547c9135b541c9cb3c1b9189a48aa5451775461b7403b7b916c3932b0c468c0a05cd4d81cd2235a1701b1a550c85d8a0f911629c2a110bb389c9bc69731610b03e164c5dbbae0a3788786aa8097b456285efb85b3b2ab880efc2a05353405f6d4d7e8ed423ada32852184b1e31afab19a0163810b9a8511994210b3c761306d0440640426c0008883205fc774974c774cbb1440aad2101e4ca936bb42d87cc1b9a009b15130bb8f9237167f96094e7
                else
                  0x89b8859f6c30aaa3ed6f20d4d6ad30436040c9f3228862eead5a584b24f9178ad68376a9a775f7c25af65257695ee120c5ed4e71d90e8d68479b881b70651195e8636ea8e255a0466a71d62b569b74ca0c26360169b49aeee10de48e449c5a8667bb9bbf739d30ebcab4b1e52d33f5bad78f72a9d41dead23764932440e5d17558b898dca795fb6e15f5232c82874d080139aa64fc1acec2ece540530ec5b469270b4d992b19a830ae100c5e15e0477238e3c5b4ad6cf4a41c137a3
    else
      if a < 14 then
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x8870f14cb65c8c80de171d10be45d66b947021c81520b316a2c4cf64deb896492d945cd623c5087563cd33899ce86c9fae0e505391805b4395024b7aecfbd82551afbe323be5b5aaeec2b01466edc001181a52a4d9338a93bdb9dce194d989905b39add88e7b2763ee6c0c527fcf355e6068971c2960ac940d49ade9ebb80f4ee8ee1152180ed9692ba9931a555b464ba18e6ee354df82455144a5986394c107c9527a05ca1b6da759854a801aea38d4bad07467306c6fe95022885
                  else
                    0x66547825d50d3c3c9110955654a111cb3363e3956d61c6232fce9270f6481470133080920e3ad94c05c1dc72cb5eb50df19e2868c7ea9f3daa22287ce93c447afb0240610190bb92b88050e79850c046575bc7279c94228cf62a1d0e78769175680af4695007a3bc0e38070a62c21dd4e77324659a11dba8963255dfce057ee26698e52bcd9c70ae545b4abe63dab52fc7c6db62eab6a96407a2f49f38835c1d35f171cdd2c953b366ea00089086c71970f17c92e1669081c04c8a2
                else
                  if c < 3 then
                    0xa07c52a8fb285ed474da780af05e884338dec5152005cc29936af59225d88fcf193a9790642c6eb4c00da9e895aec82f690b8bc841cb3921a3e49b7b588c9e85c8f8000d6341437c2a1545d647e01b79e86f19046e6ddb3479f51e39d1c457aaa7706583a98ced3d6fb85d010b315bd236ec48f742a8a65013b546d58d490df680d146acb02bdc3ab0010535ab9b2db781d9471472ef39c64fc66ad5d8beadecb0a28695815f00eca5888f7d8ea81d2c8cb6e37c709595148d25885
                  else
                    0x71281bc5442c8e60de1bc6784d1d0d5f7e9c813db80b7774d614dc07429d6954dd1b0d949c6ebdf53010ac9428a8f05cd8e80063d9b525572a30eb4d91a3b76ef2cbc133b96b53c88169860483bbea75edb169e626e0b306cf4e95ec8c86211ceec730e4b38746a6c8f405871f0252b50266e84d868440eacd069a295605765971dfa61d0b0a2c5049b1b25661719767bb9555b3b335eb8d0b6c1069394e2605d1157a44a98fdc5f360d3b8f8c53724524f3e75d93a4d4450a35dd
              else
                if c < 6 then
                  if c < 5 then
                    0xe36a391c23ae4c0df542be1713b9a48bca1476ab01a7be719ba116a498fad4ee5f54d4fa95f2c72e5c6340b1f5e36cb23d7c7479b335ae56709b92905e3966831c7c381d606a88898b2a3955ae47d0f25287cec06f42d13c31a1c0b901e7c172749199943bb4b039aded88b7a4702da27b7adb2212060ea21c065eb7273ab3ac0fba7220a36181b2e85249a1352339d8571d8acaeaa3350b099c231bf0e581557af91588d9f10a40e783cff1feb27825e20e4028661e5d78b5aeb39
                  else
                    0x321143a94ca654b954c45c873ee8f4029940851e25566a3246dc06977255bb05ca82a6629856654b3a1da9f5885f596c441a7bc164f02d545bdf5c4ddf99785c07128ed332ca6749a1fd099296f6b875d9da425baea2f99259c4ee8f217a4cb11a7947371ba92cb477ef255ae81e204cfa0ae4d376bc2ce55db4ca51e8ac9f25ee2e3f2be3025d05921b0c732aeec864e9c065ec2c1a4d9c05a3ac16211772f3699346b564685c6b44b91a99c6cb4f2a9281946c41a7ed7e6b93568
                else
                  if c < 7 then
                    0x491c72035c7319c203067df5162cb323173b2cbb1fa1eca29a16c9b5a7a14d8cce223249d2ae4b2f94dc9ebaac1f676448b69abd4a21980a13f006cbc53daaa0c019414e087206a5cb9caecde6924e8f36e110511ad28f6e92faeaef1c3e648d1e51ae49cb88d110a9e190f29e1dd4e19642e9eca6ccff186421babdc14de2f466cc8c7359f763bf217ac0c861999e272ee6df6f10734e85ef0b30bcb75bfca692143e8391b024e68371ab037ecbef774db4fc173e359f6b7b29619
                  else
                    if c < 8 then
                      0xc3a2ecb465d1c1cda8db65c7d6c1cb65522a81a885756ba63a5d09982b8cc2b4b051341cc18418deb6bc9c4a4fbf995b983dc979cc100cb7fc98e3c99b49125ce74d26e8a8cdad10dc2aa394968b0ddca7e05f2688c630a57c224f9f3a60299f212c61348be0c4c8e8e901e3ce823c6cd7b0b8e5bad5c5d8c555c902f561cd80e33984f45c70118492783d94a66f7a2cd3c88a7f7d6b58d171791a182d6ad9bb8a4ad0975e5da2e99219697f1b3b5ca207c0e40722a04072a8360da
                    else
                      0x883db91612d0570ae6589e45de0dbcf0328c4a1189e4ca2aad65c24298ebbab9f3c1468f056060b9d94b6e5af0393143f3309641269f0eacc7eb452610ecf73b38b3b2cef2a1fb6bdf794e42b6a48dddae251126eaf66eea70f36c665599b300671cae0f824b62bd1e91744a67348ed832a1de3c6be001780a0bdcd721489650fa0a1544bd7a7b62080986b613ca30841365ebae99b04f999ac370490c2355c90163337c79265e535af736525dd6d287e834ae148f726329e838a2e
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x101a8b0f9b5b602c25e8874f44b2f43808a0ecf8bb0e3d59f36b9e3dd6872524dfc1c463382b9a7539ce5d15e9ba1573c87db8bae677d84601482e5d3d8b7c92760c451a6698b2e099738c7b2ae0a915eff000210ed79d80f5ebeb18584128d7ee46c7a8aadab1584e7b8dab7e460a3894f20e522522a969d4ec05ddc6923f94913673df53448b590a5de518014c578c34b03257490068952ec155bc3321a015abf4f14c91b69792cd7bb04c6982d6de1e7c151a8836906c8e154a5
                  else
                    0x4af45f87583804ba6de8ddb8e2a35793cb66512c5e2c707b7c4a0376d2eb1b15f395bb821119e044c2158897c4380eb3e117a1674097be67d37910f196004b8f7a8ec8c69edd9e884bca0e930b9f252b2aded37669e772d8541aeb67f993879058da5a6c0c648b57baec7c776e2e421b8d4cc6050a57a21779e3c0abb6f3d4ba6408c4cd762118edf9358731f9c38438c5a7c4ebbbe45dd2b0af9511dce6670b60cb3bc0d5cd3c3a499602b18eafadd475994bd2566db8d800b9050
                else
                  if c < 3 then
                    0x9072591aabca7b93e0b40c49d10525622412ace8c9325e9d8106b728eada8643e897721c661c5742006211d4d72a07025998c9c7a94426015f4d6d3b2695153b8a09004309f718bcd73283c58b6d4cba98f4d130c0dc6a25cf1fcdda756bbad80a3c796d724c741ce033ea0e5c5717ca750295f51fa13435e4550e388ccf1679d20dc906eec3a588665fb391e51106f25dd4e670d61d90f0928ce1c75a60777bf46c7cde1d50de5d81376c7768515485b78dadb1728a5b2c90d4f
                  else
                    0x48d55f9a3af46cc860e71c5cadeed659ff0336e29d6ab7d8c83ba9c645cde75592747b2807654171d1acf2785bb461f92bab9028be1e1b3ce78f72791dcc9024abdcd4bf2c2253ab7b7a01f17751c70b1c429632ad0609b99989d2eb8825b1c92c3b335b26345d98513d0e777c59f0496df7221dfa12374412c16a0666545ea10b9016d235ae9d6278212c4df0592a64c14a18358af9e821a82e7c19eee078c8e063768a02b78640de9298b79435d803b45a1e728ee8c988f23c624
              else
                if c < 6 then
                  if c < 5 then
                    0x6a930fa8ce50c697e5ed22c67e96d56cbe0024c5739642dcb6bc244a50924fc892bafb7be0dd341a73d7921da2a818538b1a38329637cdb4ae41f73724fe862c5460db95822c880c2550518ea289a82b07c5a3f00866eb7c5caaea80e66afd0b2301332a180a92a6ce4a186e932d8e2dbbf5cb98109cda752dc797eae29e0ecbde8ee0427488b03e49449de229e2b930598cf3515390192b5cb38d03c801bbd84da2621a45ada70e2009a6b912f7881137f1f6cf88a216299cea325
                  else
                    0x3d8279c03704238c6c037e4c7499e4f3b037b9898c480b3c7775d172ed6c7abf0546f04f7c051ec28afb7e5af2df8eec31fdb554a910d426dfe1364add0cc87cd240a08cdfb4d18500397975a1b1ed4533826a4be3b44b524693bcaec2732736dd0d152c8db8b348594375ac5ec3c5c1e9cf2c432906a24b058a3a5408955de133051acfe30e2889f696e3b30c01cdcfdf02875b9ea83f13dc3cbca6bb28a5bb314638cc07b77bf1ae2a185f6dd8f3983bcc4ef1e6261f94f143db1
                else
                  if c < 7 then
                    0x9ca92a9172fb767764243188281b6ade9aa1e83b336c84f62747378bdd210ad2aea8705b1bcc8c8773296a01be648d3f19631b5635c01eac565c93189d756834c8097acc1b8d761320cabee2630e84ce4918eec493d4599d7a9372e534110ce0506d2774e8ec278ae698995e97c027901cba1daec51ba4e7dae6331849a65651ea6a1721e13e3bc5df1c015ae1d87a07ede18d626e5ac72ac61d294e630732b24c865d1b80044f7b215df4eb1f03c49b1e9890f24d3ccada232b43
                  else
                    0x3c9efabc10a24833594e90faea9882354b9a6e678b08e3ac6371a9c4e46ff1722d611a36e16da41d498fee54780faacc0dc51eceaed29409db47a999c9b392d5bf0034aced0f45960d4da878113a8b06559ebd260d440ec36bc73e849e52a84b075bdc8e9ec3ce921d75226aaf28c85cf36c657cf545e8236b0c1c45041840d0113b2c6e80a773323b21e2bc7a3666107c0454574c796e252467a77b3e79e7ab337294695bcd3c704171e8aa01dc6b919d2092092470a7607b0d221
          else
            if b < 3 then
              if c < 3 then
                if c < 1 then
                  0x6cd838c28d67bf347c291b7a3617cec34735ac9e20248f3cb0d8647771133ade839513b2a36ab54ec89674c4c1db4b820a79ca145c1974ce0d116c8b10831069b34e04b2938ef03bad74a225231a05288882294c4d087b191d26e750ac0ca3de39787b15564a185e03d512808ea8746771cba442bb05530626612658195e110b7ac65d3ceebd84277be607a726711e45ad1ba9a412d24591c741d1cfcbcd6d60c39b000ba96babf48e4354003526a95b243615843e1efaddba4216c
                else
                  if c < 2 then
                    0xe2b7b1e468b682094f5b859a25d89ad074d50edd1649d3f2ddc7201c392c2f62844ec12ddae3f34516a48f045f29ec7c16984235ee9872e3ca49430b3216e063604268c6c43b2df9892d417dd9164444caf2072b667475e689e62818f8d8aad0492ce19f08de19b0e77d3bda8eb3d49d9f0330830a4a0bbb6c29982737f488aef3a3126804d5d07aa3c7ed11f4ade8d0a8aaea7ae9b9845d051d6de1d70c8e7c5d496088b77ab76e1dcb5cd77b6d8c9c5e7bb3ea0b43cdb594429ad
                  else
                    0x4d1312ea05b3c95e1da7a3a71668a83e229c0801d5cc7125b8e2524e888e116ea6b63bc316ae12643d75edd936e9032531f035e6ccd640fe1957c2401090ee0d59b90558c5a064eb0d9dc51d480a9a68626369a82de546c518991f3875e205b511e19aa42873576b245255c75526e2ba447a62c518d4629cead56c095b2bd3a85d3f49e0557aaa46fb5faf49488cc459e4053842716034891b714ea6ac1e95a4de786d39f9d8eec3b7a4b33a37cd3e9607d22037dba6b152b8ca1f9
              else
                if c < 5 then
                  if c < 4 then
                    0xdc0b44b7c26777291b867124ef1eb2249275000eafaf5934edf2d90b1e8b66ae69d1b6fb250a7025b180722ca9da6ee021f9d909c1f8cc2de39f871468ff0de2f41b89d18eb1da81a025b57774cf4e6323723851de86e1123b9fb965da4b44d9826118898a1222e3311401b7ea3b6683698d229771c2be035ed0d4c68a8fc18e87641615be305a7c2dc5425014535b787e8ea94529147824406eec0e2739b3b0ab4e7181718f9d0fb446f620fa827d0e32c12e4a8d4381237ab4d17
                  else
                    0xd6160972d56b94086e5a6369a472e060283082ca027b446304782da5c32c8171dcba877522810f17184d5c9aa7305354ba4ca0819b692c22b949e43988619287437175000f172dea2ca73565bd1e39496a797af4651c0d765da53628fb89f6b6b815b4b163dc808cb82f8de56a9e49bbc6e3434a645ae2b2da62e3b225ba9765d2c7b5e25224435d86eb59481dd5b225d315421ca55167331161dee1e6b13cbe27069934263eb6c9bd2a147a880e2e21497a089f5800cbaa0291a8d
                else
                  if c < 6 then
                    0xe62b58007998ac3dd2e7be2c4f50aec88c6e9ed7712204382fc1a29d25a04d98902a92da2b035994526bbcd7de0d5831b194dc3565b8acdaceae6f1bd6dd73247cd1930e92664516638f15430bb76a503544de567a88479e51a7905b6712c6d670992d7c5a52365aeaa74a005a61f33b91ef8c226735a803a4ff2aeb3d0c4df949089c4016d84753a9f2274a572527014e85f11a66e233c89155319069ead30c9e266d439ceea8dc8cd263b77110c1511872b701526afb904ccaaba
                  else
                    0x104b681a8661571444b32b2c14aedabdcd4d7c571329e5953b6b9d02159dd43126a23407f115c6e0cc29bf8c5351e44c9ba0463f318cd1661d889c211c41d95a78c809937402fe9435b7336a0556b418c58794e8170e2f0932db8062c075a489844a6983c3f6eb13bca9e075b1fec81c640c0b9560684022cd984682c8b280dcb29fba1b763bc59543ab3e341cf2af2fa785df5d94c852c36822224c758d1eee14c80ee87374a967ef1d919ee64fbe9e166b802e6b079215798c351
            else
              if c < 3 then
                if c < 1 then
                  0xc3845d37b23bd617ae5e930e1efde85f06d1d490c3b6247cce498c66cb86335ce55aa48e99bbcfc3ccddda098bc803a00d2ce9e9ea195a861261c7f3765b5554d4e49602dc094f289da52344fbce5911694f4a0ec9a026ef644e5b74318c128f74855d0ca2612dbbc7a0cd488e900b686732cf139143109daec1d96327806df39a2b3bc15bae01eaa83385f0b7551d8be8b6194b095fd78115ba72074b65917d4cb4ea27f7c2b69340937b5e51798ec8a5a91a6936e7db81c3f94cd
                else
                  if c < 2 then
                    0xd80612c269b04d3151328470e56dcc428647f1f836585346a7ae9284ad4c4e7617e4e8739f164546e3d510f437b99c1f4fb8cf73468186a3eee6fac1baa8b6ef5c328910216c99757d82122863e26551d9041bbcd53242b473172e7217d68948b7a91ee667a40dba1add1d76c121c6a938a903aba5206f26860654802e2a6fa872a97df182c3f090bbd6a4ad403112a14fc62a7933dd8771ac672b2f4252d7408a71ae09937c7622961ddb62675e48f041033b61758de5a50a98695
                  else
                    0xcc21248a57e567b723ea11b96bcd7375ed84224edb3bc45d2a0178edc78c1dcc6a072a023ce9482a2345386bcfdb5c2531469ba9b7c7e9c2e58627902ebbb1de84c0ba20c8f311a0dd3999a5fde23e8e511a67cbd0d155f28441a1b5f1346ab95c98109a1c64bb736e3af0b6cb7a721f774c68f70763ba8c8926694a09c6c6675046c09f9e8d770b74aa702a3b932c2fb988098e57aa1dc07cbbc0993ccc08bb6e62f1f1c464d89f3e3b640190a97cb22e88754e574de8c82c3c15f
              else
                if c < 4 then
                  0x4f1df268710c26bb9d451de6986a26ce3d8c2a4deda13f1db493f0cd691eed17c63373c6ade258793a08e79b5e74a005c2b57ce38f32de21bcbf5533cd27449fa27c44a4d216dbe4b14e972c6a535de10595414534bf2f9c661d1e5556567f1f68fc5855b2eac168f4211060483e0829f6769f674d494399b6a91a5f3a21008a15af335c84c08ec40b6bec0d4d3432a9ca689ee99c9a50e58704d85319eb38770316edc1c54cb02ac668f18f878ce7a40346a0637305aaed85240bb
                else
                  if c < 5 then
                    0x81e33bec67630542e826ed110213c8083187a8e31bbe15624055cee3baf2b4c54031466c63aacba58e83a5e1569a330a9745a7416e408eacb0d5ba3382d8507c3ac3e39e3321af12519a3935b4194fc510a2d96e41bcee8159ca87ac70c8d77530107989a05ecdb5eec13714be7b6291a79f68e81b3d0665e3cd73104903c947667ae63b833256d541154a7b0fab53fa676de445e8a6001216c101519399515a6d645a70cf1f1cc339c5fb3e6151c62de8db8dc9b2768d121e66e68
                  else
                    0xd48a06807d942cf9dd1dde461a4979c2f19220f0472b9d240ae3fad9dbada12b2eb6908635200a5323ebda5515e22621cc60558b370df12e75f19bfba5ce26a5af2289b2e6c3414655b6ee5fc58a1e7c3713985f70d04fdf3b1c66d20b9247108341a1650405e6820f02ca263407898108cbe94bdea45ced261ab6899edc44a601e82e8511dd40ea0593cb2beb3a58084eda974ee42546a51fe0c0b7110a418eca87b932f880a587c5244b8d5a52a33b4d8445a7e5a5eeb3c203b64
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0xdc15588443458b08b21ca8ddddaee8228bd4ee030ec4a653528531341b9d9492c6b5f595817848ec829c82e5848b5a8c120c009e901712f4fa0290d8189b482bcb558639420695e79438189b34936c0d4cc8aed7bb772508decd07b10540069929715578137178ece141a50aedfa53711b069abc26045013d64a6b30572405e498143a59633503796bae5e9929f1ca0776b7e8e8fd41847260614bfb7f7b4a798f2adac79511f71852a5b47002425486972440dd48a445026c4de85
                else
                  0x3ef1bb0b5b055cbaf8b41ab83ed6a2701cc35d6f34690697e0ee486f82a89c489a7a735679c367e41852e436a3a0ed04c62e0176806db8659dc351cf058615d17ab3590b36436a630946038a95e0c6c25ce14d5bd53a51af3503c12c0bbc7afa3c6411256662bedf2f4f20c782266929aed97d2ca7e5d4ea935e5c80dacb458942d0e7868551f1aef3c4dcdb4ea9179876b5a6d2cae80a3d650fb2e2297d38b38b2f8f116682a07b41c32247b27081f0184872899d7d3a8d6422d8b
              else
                if c < 3 then
                  0x1271b3713113875e38993a6a417c453b49ac8d962a55d1428f8f3badbad8a83cd65e60fcfc97c46b251d1fce3b1fdc6e18e04505eb293a8e693598810b75c4d9ea03899d77a8aa79c371523303a2d095aa490c744d786e885b6228a1d997bac420e302914f937437cc0e35fd9c94ca2c900b2972c52408f6751cfce5e341c523495b97ba1d22055242374cbaa79ae856df62db2d71523bd4046c054682341459a86019a6f4793a45cb0fbe9d59b9277593446b8e5934e805ae3b9c
                else
                  if c < 4 then
                    0xa0d1da0e302f7f6e7c6b7b41e2f8eac3b93402fdad00a8f25afca38c5ce67c738de3c224b5ca0392b4a29de8634d4793e299aea1e11938dca1720f170fa84090bc09ddd32b817bcf940e74c34d4a8453f45a80c138f41b48b36054b37184b5c30f86ac1c260ecdf9cf74b5150428e75c7de82ee9a0672aae191469b67f25717a53322ea0e9b1857085138063b0b34c01c8ac032967ab70825c9d13d77f3abcb69b21b15c50f2511f522b312803379514ae8d5e6389cb64f0c0af598
                  else
                    0x95195171c2ac58e7d8041838cf51a366515394c35bdea7e74312cad09a286484e799f175ba47001143c5ca8a2128988ec317b579f340d40925bd377454b248ddd6815929ea9f0d58cdf7d138c887ec7e26f105990d7178efccd6535a0e0462e13263bc2019245c7455b06dc4ccbc672180c3084c45ceb3dd79ca0a578ba4075229ac42905d032d0d634eb4eaecb08450b50a784d0d8f3e19e2b78e776094990c721580ba33aa0bdfb6f13412beda49c888e1bb84e11bce7774294bc
            else
              if c < 2 then
                if c < 1 then
                  0x568e144282018eba4d9eb9317030624db65d1de01a4752e5e501e8d4d2a4ab580790e0d1ed1ea828ec7bb2f687f29e84244d1cab6191d715393d07dc5f51596d17f2e045054a036d9b166394d29e0d5b7cb585a6c185396166671279a7676b84e74ed112c684283a0b25c227ac2e0c25255d47586e8351e52c984bb40dad1bc8983d5770819dc1d613c615363872cd769989dd2dfb51c9566bc6f669945c8d87687298eb540b8766bad13933920389b3435537107829631f2dc0d4a
                else
                  0xc394a1e95509b51429a1ce36db7d789df9601483a656cef1253877a169782e6d1df10a52db3d4e81d77b6f452a2eae28e82264d997e12c249cceca81a9b0ae83b8818c728e4ed4675dff1f8a4e9120a617aad8ece51a6f532dcf56f8c5459a537c399168806adcd5d3907b39621b05810d038a608393909e92510e6326dc99378e5b3ba0598122ab1b042c5b3165e5a8dd0ba763514506e72eeee017b985b622d3fb2d099e2114b056f2de724ba471581980f16a8a9ed1a18cf2ad4
              else
                if c < 3 then
                  0xee38cb8c21aae1b383979946568a1852171816cc001e654a104d2e9478c19dddf52089e63485dab1a302849c462291f346f8a67437fa7f4a238c86f7bc77e25de7e26a3277983dcf3c70bc6cd759e972db59f7dccd72d7645ac6ae98ca2facdcc2260342b2b100b3eccb16d64661d42e56c5703a9ef1ee30926ee05d9a7404c475b138c1cc60820de5a5ecd9fc1a7737c9ea683db1fccd32bb0ba3e99070902ebacf839951e69da560ceac538ac3502c8d2c2109c237d88eba20583
                else
                  0x51c7c3b5ca751ee71194c81f36182da0e030dea3a10618735d59e56729e47e6ea07e1bf700a205ccb46c79d3e59cc83a570ce5f1867b97c7b0d6d3001356c6ddcd2d0ac3aea458de3d0f315e0327a832842d595627c08ccc7d66ee867a1a3dce229c099a5326abc3d62364a46c4e5f6672a70b158b7207c17cfc012236e21537a93dd9ca7eb8a206070d8a9da3c360c75161d323b3f52b4646a402ea7c5d94e4c23006216f073206000e858a1228f1c5d1f3aa7176e2ba363022ddf
          else
            if b < 7 then
              if c < 1 then
                0xd53ba21df64721a0e58aaedea2c0a8d0ad366f79a0f152a14671523efe07d2255033ba14c6e3610864445c3970ad16677c4866b68c5deaad8a9112492449ac91a6a25597632daeef9b0065e8dd3ac88f08b671ab2d65219d5b6d384985dc2825cf4af758d7595d70eced849474d8fa04e7a5aa1718cb17971d265aa6db667ae72dc22700af7e8787bb5bc2518a1e205ea4383c5c6e086a9a980f1ad8a5d6c4f0d16186b3b77d8388c106e5089e8c904e9a5eda2b3e36cf86b9c2a21
              else
                if c < 2 then
                  0xb774e2f2812c4c6a068888110586d6088c5dcd528bb3ad392c92e6310d918927a100228bdb21ef284f1b92d0e93ca36f304c9add29a39364e62f6c3bb1bf38e10484776cf81dc8a8a790a7ab881a8d043275df0069a050c206341d927a287b9415da9f71f2edea3235a0ceb6452856ca55a7553346700ea37d1a2b21dc1f7a4372460ad83b628a1e1a8e94e62ab63689accbb335e80bc684afe1ceeb6b9d28c0b1161a71ea600ce2b8b719d18e5ba098a4bd75c12008976fc9316a8
                else
                  0x544b05b7027b341c6345446735f38a24b160ab0a8d7db17a0265102d2beaa2b0508cfa12aba1eaa10db6b068cc5c4c20dad79098a5096e0a98618625d6fb1aaf9ec3ae2bc3e8b00e10c234620515a72ababf8165af7cf4cdfd183842b2dd06b26a3eb2db547a6a3ba44140da01555a95256369fcd22ed75fb47d59d40cc9298255213d4cd528eaaf5d9070fd30c17c7bcb15fa2eaed949656a9d34278db772102cf2c2acf8ee33cb7d17c1cdce5815a15a503f2ba1a897450bd2b2c
            else
              if b < 8 then
                if c < 1 then
                  0x4d6cd07c54487e932637c0fa3033ef95ec419941eb8916cbe91d48a565429b3aa0e71603ae0d1f10020a7a179858fd42c0c3d0e9dd67adc739afb85bb3178f7aa3b33248512cf65067908ca4c3cabd73d5b838a2b479e4e199135b5272ccd6690883c5a73dd3ad21c9a2ba627f47aa7af51fcc9a5a62c93c8450ed2b580a80646042b588ddab74d15b19bb9048787a3bee98895c53755f44587a63a10f714666355d4b5e03e690280c5a22299c546d996bbdabfc7cfd9d27601e852
                else
                  0x79b0ed2fc8e5f439d452d289e2930dc3860657d0794400ee278356b6c16d258b2f3965b3d5d0a8605db00e4a5eac1438c18a5488bdeea9148c79514dd104e5d7418c80d234b9e3af09cf6535ba4a38f2b020d2f1178f559d3b126a6b5c77327e4c3367e8a1c82037cd9887a785f2ecb1ac2bc0d064d087741d579be237bc2ecdcc600b227cce385f146519e1e1c7c8d9d09627522ef75f84b9747c5e0ab83d490cc26e3ba4eb33072b84595bc657b1e5d25edfb278cf15a4031807
              else
                0x2f6c80eac5a7aa978790fb62bc4145ce2115b82c2d646ec1f1cb14d0ab7113cb85187c1a6ad3e536f98a524e81444924e63c15d8d8cc0e9173339113903f1635db061c6ab967bcd4779c4bdc50da0afeeb626dbb1231a59a01bcd684abe4f99fca3296bbb6c1552e3736ad484e96d9647abb79b59980be0e3c7225ea2c8264e42a1d79325eb3d8e0036157182bd5904305a58aeb71219f88072633b21e51265858f7c616f759ada581de274888db60609fbe6612be1857ee7aa855a
      else
        if a < 15 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x849ed051d939c1dea7e61e51194701b779746151352bb1e1b20613f2e278a7461008204beec33a0ebb1b4277d6cca778f2e1b302c45dcb101853616dd1057130ec4916945a2b463930c0436c580d81014c1ddaf5e31805bcdb732b4573dcbd20210dd1509644af9d08b6b477a0025abd2f37a54a45571de43542ed26ba96c4f7625ea2ba62c9604c3f0b876964619f16d2600c349ed1868070e70acdb4a451a924566e52aebaf5810f423bacaef7023f2f9fc43a52121e44305559b
                    else
                      0x31dc4e3936904ecbf52f18ef3da0e4a6805354e55a092a61eabc0aeb609c17a2e850953aee1999ca444da4638b91471e90cedf17862bb14dc396e2c400f229a937b4471b15e930e9cd7d8582324054455cb40793572a93dbb24e0978d475f1dbe10f1de67d912f31a1a6c28fd917d981ea3bbd3240a982c486a52febcb9f061e008a2de0c7a4abee964a399e1fbae474f284b015fe0aecfae0c946b24763f633cb220515b8ee3732e2c7551a7ee4c1a1dbc4fe78cfce98bddcc2642
                  else
                    if c < 3 then
                      0x2fcd29cfbd0e3e6892a31d6f72a8f3e0ebee2e4a31e90c2d1f210f3fb3b2d286147626215799e1e847d79c7e8e8b0e953eab8f5c8a0f28817689725d4c0e8b97b168b16bd1b0997ac740e8c4c4958525a8f36d73029be4919c770d0047f3ace085e119a29c0ca81449013ac57732364777e9953709afb3c9dec5a2a23558220893381658079e9c05185582e40998b1b356645d6b5952660bc1714c1766114fdd6dfb82e82b7dd4f14726b0a289aebbb21fc4c79e44bd51304b3841b
                    else
                      0x4647884e599bf25425b90ce66c1424cc2c253f27e55484d6c9d0e3a6ca0a284355bb7a95d5e739f14622eb719aefaecb0fa2bc65578d6f9bcd88291dc368a1c95ae6edf24f9c9307ca425436175395c9baa5eb8b45fe4c36dd32a694f3ae0cddef6ba0d8a92655465f3658fb5f9c39b7a6a2170ade726a53cf6de028469198034c08946fe69dd7b9ea4e49dc25ef7b30504d58bcebf48d2808e0c61aba38417b92e6ad1f2d68c0419f8143699a5b05f8334e89da6b7977d2ee6d595
                else
                  if c < 6 then
                    if c < 5 then
                      0xaa392be118f46a54f796b5ca6ec29549144cac74986912f1bf93b6d50aabb51ba70db22f18611a5ac927c73d6c5eb1886e0243460842466922a1f8209ca7a99dae9e049161922d18ecbe133dd43b6706d479228ee6f7a1cab787b672d0360e01e90031359ca1aa4d71167bb8a633c875c7fadd1bf04295b7906179cf052bb7c6d0b0032a9a53cb25ed46da55e66b69606a34a23c1ceb8400a5415449487185e763d5ef212f842abb7751312cf9f240b2020b52b2722ac8373d134de
                    else
                      0x35c5a72c16da713cb0a7725594a768e9507eb9a52e1230be32086216063a5f98c38c6b764544f06b90181faa19d9c17380867aa616db71aad5f13c76abc98818837c50b73958283628716ef2388398666415a227db6f0f2a763412d0030fd1dc68a17b3a2d902206dc372d76291e72878fbb6848a63c7ef1b46d3c4f5d76e5334da3dc6b478dc6249927d662eb4fa2b2d72bb470a2cacc29a0597a4ed7ea1eb4904a436a08d1516ea771a59f57bde29f409de5e89a561ea643cc33
                  else
                    if c < 7 then
                      0xd4f8103387f499c44816e99cf39c02b6338a6de8f7344e97a28715c615aee4f7974fb1b2a400ab0079912995bba8395f8e3726793260d2e556dcb77b973f3678781d5881f7a58b017856d7b89a973d64a1da39863013d14538e67d319c71eaa6ea105915372e3ce77583aae6dd19e6e529061cb00179f42a5d96444674b3277d864b0c341059338830d46e69a21aec141d2991dd59c1e963a7aa092d5e13195e2e753f2e67edc6d206714e197dda35b78c1086065a75852e959075d
                    else
                      0xd904399922191d127ac79593bd27271f38809a16237ce15ead1776dd83bacf7b4f513d0be2bb8011c78ab1ce7bb1f08d0a02ca7a58599927b95d26251a3ef78bcbb52ed30c11a7561b3574e9e6a7911b6b1c636de497cc6b1bc700c10f478dc8c8a28818f71f192d5212882910f61db1c46328787ac2383b9440a134aedf05844d9f9ebb38f2f3e1c4c7af6a5d548ac73568a100f5e7e423206c4b09074990091eef72d4841e850e1d521519d75faaee907da6032123c5e64a0cf1f
              else
                if c < 3 then
                  if c < 1 then
                    0xd2fd307300366ae1590eb4f93222ad902a0a93ad9d591d8aea46c10510d97fc28e4086176eb34a377a5c73504ae6c6dfc9591430d4c501db05a9665ed3c927a14612ec3037a60d4c8c2931363bc301828c36c8df717675bf7bc8b8a3819a0750526dcc84834548d2b63e5a20da14c17c62a646301356d33ae47ecbe8aad452c8cbeb9626aa43178d4629b0247653c404ccfd276e06c536756128c32c52f6bc909ad2c98f214e677279dd10c494ab07984193a18fde08333dc945932
                  else
                    if c < 2 then
                      0xdcf7cf21e6989d1b0b9f4b4b55b89529f5e8cfb2c1bbba558af0a0674c83bed662783203967b3c0cc0113bc730b9419ddc410fbb7a71a4d8505fb951c5516dd0f0d256582f0883ddf1eab9a327c00825410a59d0aa760f6266a60d6581b8c588f1a924154128a11b532661268b18dc86d6aac9ddfa11b29d3114325991a2c8deb6153d732fb6143475dd320d98e468a45e7a4889270419632b940623dae6e261d4a46b5e1d5f94a7d23d09e2a367a1976271d460e4fe5f60e82da4d
                    else
                      0xc0da2dd1dc9998cbf30db5cf7a1dab9583d5a1acca80d47032b6a09a13e2e18a18f29b335d7cf44efb588965d180f400283d21032589cdc52b4875fc19202360e5d7d51c9c466908667c58430aef954d20b080d8a5fe23d7436321c651a8e0eb3f3476cab841e2417266d6ce8dd6635401bc5ecd91d654d0d7c2cfab2bb7cf2d05d2f36405dd4e3daa295d5cc3206d48e5e0eb9865c03b665dd2767bcf8751d39458961d8236c9c0b3428aa6f15fb6aac9b4f77361cd61e0e1ec215
                else
                  if c < 5 then
                    if c < 4 then
                      0xb98783c8487727741e023ca283524ea8055c505ab9a652c065f5aac9d095993d35a536d3de9ac8b4ea4a1f21826648b1b6eb1c42804ad4666b6e3335dad3927171e64a9c09e29589ca7be4ecf91ed6b7d5389a0cb97c859ab1ad7efaa924c4f0210506724ba74a47bbb1d30282c8441c8b90a91cef95138020b0e70891eec49483261cc1e7c797f0230e8169d02802e42c59308b1cc4269470b595750737fbf28ba670ca78143d63d2dbedeaad185244aed658a195fbc5b0e16dc00
                    else
                      0xd3324ed303b82e2e82c6a0084fcf1e9ddcb4db4ee408824ddeae5b196504d4398db26e20c1bae1653707ca4af22d095970dc44790ae7899720204ecdd1e095f1fbce27b31a3b02935016927b9e7a2f2cf4d0ecfb685f18d2f8845dfa06bd244f20156f9ad15107c02a30c8247834f8b09789ae083244c11c43385daf2e4aef0809b8aceac6f79390a632df37c726a7e94498d9914e34dc07eede17151e381f591da14fbc20227d43d7b9addc755dd7977cb6d92cc2bc92ac489bcb7
                  else
                    if c < 6 then
                      0x674b3977531e1b24a7ea23f630a9cf4556468e9311d95ba5de4489a3964704a3b1aa94e9a594a1930b76c9221501a74a4ef6e726146770661248902503ab158599985e40e74eacb646c833e12cfcb64a13051e68daa36d8d9d854bb20a0618c6006a203ae378241111a12ba3dfac7c6f174493006e1390c7e1a476d687d6c58dbcb0ab3a99e9977cdbb9b8165f8ad13139da3b8a9d4e65427a9166d4c1d8cebf5db5b59b449a5a2ce3318fa04684c1a1089a5b2400821b6b1e6d753
                    else
                      0xdc4a4b295f12ef235ce21838355103da96d059265c13380802403d88645bcd6fbdc82a7c786bc9bb901a0adb0c4f053e025ce2aa08d4cbc3561b8e5790d1cd63403f0594ca0b5d8778bb0a4399f993ddf2315925659cacb3ab221458e1b3cd8df0b9e8b4eac3d964a05a6119db3f601d0c121ee6026d0e0bb30abd5d559c94e8c4c135fb16b7c0b02086ef3d66d0be716f708bb67596a7db63b5386857e9fa2a2b1a69bcd20074fe028e8c153480838978cebf3b77450f3ce79b1e
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0xa20ba7a319e6434ef23b9b9466a6cf5f2a42d0cef006249e35a01aec16d00e4a2021bb9f65a4f2548d0949d1d9b4b0f0d82ac279c69f5379dbc18541af71b4a1a3de878352785307ae00110266ddad82b2660edae498fce1a6834852546ebc97556e2fdef11f00d4d594f3e1652603ead58e99c0107f149469637a2dbeedf02ad62b34b39ea335ec9549ef622010b5474e12a169051bb0e5fc4d717c118394e9ba82ee27ca7ef1b80adcba58826ccabeb5b17979026b4870de0d699
                  else
                    if c < 2 then
                      0x5806ce765c77aac46bb4bde6c969e427b8b7a4834939de424399d691120b6813f3db92ef6e52db74e6c79b74213fab7b686554726d872a46d3c5657243c45fb36df3833debbdb8f8b2768cd62cee29af0d9b91d35e039de9ba80ca7b2778ca72792b94c0267aa90b241696a94b3703b596d86023ab3843744e3b165987d10f3b648f49589486470e8039eabbd39fcaba8e84d38412a05e8e9940a7409efbe0e5842fecc355cb7b99524cc8e13a267c2e9d76459633bbe399c5e6dae
                    else
                      0x738aeb8ea551af3b137d6df40ef910e4805a7a4b0bc0bd1d053e70dd0d13a20b68791814d87bb8a8373a00a567ae6059f2f5f99e31d0a247acdaae8c17595f0b7c772c0abb7eee3526b42a36d1880dadfc7ef44f1717e188e6091926da64952ee47c4f7ad6958554980392d14357b44c1c679b31415eda2f591cb1e1337596fb46ac18e31070cb8c8969d7803cc0ec4ea8b089d826099dc513b2225845700c3b64c7eae6c7e74ec0e2b54dac8423e57872d5f477813b819f613a858
                else
                  if c < 4 then
                    0xa65eb7b018e0a6490331318ddf4e853b9c2ac8226e4e5083a096b0ea4a313b9c96c0ad84f1122c22a68809c7e229ab287504a3cceeb9c0f67b89a6a5e52c0240aa1b8285c03eb6f3200451aa10264df20e798780168cf5db7ea51f7649ea9a7c88e4310b04b6f0fb4675ca91d16bf71f4f3a653f2da43e6cdb7316234f2e29589cd5ac5b4c8634d0a35cbaee3ae8b62591465424b3f36928358a16ad297a83807d468a21b495445fca07e491656d1b194bb6442f85dde30c439674c
                  else
                    if c < 5 then
                      0x198405e8a800d8dedc7e6c07834b0e6801c140203412b1cf780b5b6f30d48495ecbcff20071856a72c7a12382d8e974d0ea9f3a75ba3cd10e4d9c4a790c0785ddb564e786991a6a901a9e8be91b67eb5e1e8f341c3c6081591a44d0ed2eb690667a344d780edee410a3b5aba6bb39998c5d37f60d47a0299cab7d036f1d22e9729b653db815d5f974c18c6a8c6e82b3628aa8e849e634f1bb60c0cece5596bc533c045f745cd25cf3b567215f2d76b710c315aa02f6b5ca89b1553a
                    else
                      0xad904884cd20e7be2ba157d71b6877a6218849a741f008cab0a969956e16d29c1dc5e03aa5e162521bb5aed55ce6dc6d31c5b45c22dd1c4a354ed1fa5d20e50e725d1326f6bda4b5e0428508c38d7cb2b875fa8f686db15df757798db56ebe06d4c807270c20b240c2526b0ff1249b4f7235c09e0280b20177abb383b2ea422f251ec0073c551b64702b56741be21b5eb121e7b6119cbc8e83a4acf2bd0e8119d88768e0ae072d82371bb14c8ed7de7aecc82c5a70fe2f9019e9831
              else
                if c < 2 then
                  if c < 1 then
                    0xbd295c48700b68975096862d0645617fcdd0a192f18466d4ddc3a326a535ee5e0fb072e93126d86d505872e89f968d5adb8a85e0460b7fac9cb0a739c8c3a80eeeea3c28cced9a289782440576c438c21907092c16a76d8eae8e1f83ebe449d15c866106e3de0e4139448cc82321504c97294c9e10270e1865c4b3b607fc1e4964c7040410cccbf19749c28b43a8276980867c2cae39f0663174a21d6f0058a86516275e6cb912b59640e13d15f342ed4678164955456e7f6aaf6f6
                  else
                    0x7cf9301c520a5c0244bd58612387fa300c33eb10c12ac8f20557b3562712b493a9df5a19b09a27cf3550e7aa5375f4d7073f10ea55777179ca2a024cd82a0816998e3d84c547b2d18458dde3353448358e99dc3b03b2330ede8b1c387498f1fb7ab462d2a3c0b0866785924a8b704cb52a84ac77e1627c590196aa777021aeb36c98a5bbe0037c2212f79dcc4cc168829f474c5865e734c1e1f2655a88f604876e152f0548db3ac653c69651c3e7b2917b75b7b232007cadc696969
                else
                  if c < 3 then
                    0x75f9908f82c9daf7647ae726f1b078b1dc5d6bcebb58e5ac3f6c6be0701aeb70ecdd5b2f7c010f09560977369445221074098d6c65766b9a8beb6574c20f1d04fbae89d7fa11cceadad17298f2aa08c550e30e8f4bae3128fe90cb429d20fb52c477104a94d6785031d64760283de9e6e989aa91dacb0d7c89f19405b6b19b61f68fc9c241a7894db9ea77b237b1e5e9da37259e1c29f098e23eb71f839b9640d08a9a0702c064a905c3d9722c6eda66031f41ad18c46792e91635a
                  else
                    if c < 4 then
                      0xb3c4c774104cef12d66cc5d2c40a79ee09c5ab2c0e9181b55e0a695cab79ee7b357b3cd24627aa7850cdeb200d7e97c8b568682186e4de4b4262009476c02fd8abb60915215624fb9782dd4a876e869f1c662e6f0dca144691963a8155545b542a2e26233ba88f8e35ddb74064b18b88c54758d7b0b2be84b3449e0ed4052e7ada57c945d2c14346a5945c41a93726da54a53471332b92ba6c8e7549ce632fc43ce71d7003a13009100c99214b26002d27b683c7537ba7357adddee
                    else
                      0x84a2f309b38509af381496d7084a5b9e20d9b9626ed2adfa0917aa90f2cdf27ac3530a5d4572d57df8dc2a372b5af46c8cfc91bf14ad595409d10104dfa18238911e3dbe0d718ae719e097bd85c53a821b50c38b44182c6e0d6f0e22ceb7c0414350814eb831f20cce14707c3a433705e5e6c1c189bd06ae105103720ee312bf19edd4eb0c9d0756bbb1276999e10209eb32950cfa6f2855a57b2c0196465623b485c35b246969905a26229b422251c2846a7d67dc38d5ed012d95d
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0xa1b6cccf2cace44751312a718211f34d8a894a6772ed4f050486b7238ed168088a8c82ea3f4bf3d07d06e8f125acf1a9f33565113f0fdc46fb6e63ab204529035414b63617390af548e48f4a26cee121124acf2df08662a3531dad1d19a97c1dce72cf7d129da14316650a3445647838da1310d0f610c9de238c1134db9045029999ed480dda42ddb58cbe64ba3db5f1e5c5832c64b0cd247c56acd54a0aea01ca4a2c668d1658f65eeba22197827d8aee4aecdb6cb651ea6f28520
                  else
                    0xb2190f00d0162f3dcfa5e46dd8a43cab4f36d8575076a68a287111adae508129126e9a1d7dd6c423a7b3a57dd4a33ba5332f001e3ee82d7e0f41cab8f31bb46c4d5210c56903ac7c0b8f26bf202e2cb3627515051794df0ed88db60dc26fa71f3a1c3027341340dd9889dea24744288c839fbd489b12c46a1f958ea2888502745ac578ac993eea2d18e701ce38b8c38ece59437eb8063695e20a1b96ab608c4b7db3ce9a6cacbba0c1a431b42477d15ad9a118deb622f7432e6d469
                else
                  if c < 3 then
                    0x94e624bcd0c7ded84a32ad38851bd9d65d353d9b6f95e97a5b97dde1b5731f621f30b2aa49acb9163e2ed8bb521877635b00346957f5cfb4e02858eb096b0f2b6a818e08051099a7384301061309cde8f7c074928564a4b2daa559cd704e078e0647c515f2b9e5f3ca1a4ad1b233cb81f3d893ba982423c3f254c6d18e2f7d168c04f82e042120cdee9290742727a6ee2d16a4ab9cd3cecf075a5a204cc8c73cdeb16f8ec9ced7e09e64ae06b9bb9f25df083ee557c383b4231e875
                  else
                    0xc6839c0e146e949b22a32e5632a0ce3a422c509af5bdbe4abef512dd6dc827c2fc285039a1ca8596b4dfef17d5df8399163207132d00f25d4921ee052d51368059a1de67ea2c9da91d6826ba979d102111593f26b2d2d9d742eb550ce3862a5249785b530495e889865c7d792b37652a5a0061f72fa32a0e6f998fb0a028da9de53e742020a9f69e19e12fa3624f2eae9b8b9860314fd70a28159010ec491bc095a5acdafc524a68e6a950416e7408112657a6799775c5d2e6bceed
              else
                if c < 1 then
                  0xc686d951c11d6f0e669ec33b4b27b3ae20a4356df3db321d55220cb813af6dbc6cac3019a1305ff1246b0f35e99c01af3799ed9d4df158bbf84afeeb9a33742247bb558e58d4e7395c078f0c11ef0a28d38fac2831b045ad44d89716a9f39689c55821d91a8a22e39ccf97c47652397a43950015de19038722f310010853d9e0c07f2612282834f29d405c5db36eb7a27887b1ab5e05b943a88f1b3797b6cda2e16ae8195fbc98c7139c5628172eb338d5929380a4ebbc1d1e404d0
                else
                  if c < 2 then
                    0x9ba89337bd51a0d858e13289dc6bde5b6d06e6001beb523a916a4310c3a1b027b381fd4ae0096e23351ed6232873455a5d33e08f869b52ba29b4127bb3c7cd815847163bf3bada3249306f81000ce4f10184990ce0b64126b0d9738e28184a331e2312391e12d401041e56ac3e432e7eee22708a8d4453aea51b5630cb1f0e8d626932556acecd3f8cbb7e59d855cda84559b27afd66ae6292532e449f896db9af23671173f102274020b1db4a9fa344b77c5e57096855ee78e4bb5
                  else
                    0xd33729d9e65c19ce98db405cad6114a895ecacdb6739190039ddf9369a899f1a464a822d35c788e30db9cf743508b3fbe8e2cee935ae2f9cc6562a0c2abc32de35db1e39429ae433acca72ede6ad7c7e8f9b39b51308488557284ae9175d1011a826f03d7c083678dde55c4cca2b4ee469ccef0be218cf3868f6bbbc2c3b59ba8a248564d74f103025cdc3a4e2240a6aee3500b79998668ba822c7ce0271baa4b8585dea70b8e50cab759a447763af50f865def220cc081fb902419
            else
              if b < 7 then
                if c < 1 then
                  0x6e043ced050c12527020feef860912c0adfbc64566501a0883a51fcf5d6acf68fa8077c649bb9a6c22826193dc54406b6236ca4b2d5d2a86f198243310690186904d025c471b12224de18212ced5c04bc5462b079904fc145e8c7913034aea7c977cc46c888121c6eebb4e556de93011e73a4ba65ec2bcc73394489e05bc2e71679d25852716db70312d6bb66f6667e615d77234dac255042142992155ab84e5b37be50bf737766ef016a4dc072faf60cd921cfa52ed51200882ac6
                else
                  0xc883e2c50e9bed980c3e12db85c231786c44d1436cc3b98f0523403e26873c280f3445cc2b24cef24f3337a199bf486f4f3a033f51cabd34c0a8bd5e287a4ba0fa0ba11512d24979bb41a7786db30031ca152c2d4e2c421c9d4352e7e5f0a005c4de0001a02456c29f5b7ecf5e0d8c8d09864ce3055c69cb612c936542a012964ff1e34a1508a68edd712a7616c183ecdb5c5492722d4bb7739fc18cccc48837b65ed244c91efa053256c5918a5171607c5ee0d8597e1baed234705
              else
                0xf04838a6b2a089c42401ab6be9ce03adb0a55c8d3929fec02a5b558cf370d67b54ec4823f0ea9e61a22e036e7a65940022132018f5cca5eb5c26d44b7cd36278a5944e8a34af7994dc68ddf096c97dc4af02216104c69541b2e1037bea2014b0843810a2a731482bf4167bb3ced1786d06200a9735506ce7dc0cba6a1584f081e3aed7a08db6d1d9a6173f6b6f32c2284ac5f6a20869aa4e3084d4ef4ce87a60b01d381beece4d0fb3baeb8f281b51e4185f550d5db062a403d54d8
        else
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x628a7cc98b4621d48f69b3408951915d5a3981102f84e4c5bfb451d7241e5e572dc5810f4d7d2209761f19f4ec144b6a764a304ccc1687c286bdc057eb002944f42436c1faecbc0bd5fd9c163ee1cd8b36da740b0411f12538a738f0eddd6c16332331ad568d376b862e690b13a829c5a6cb50c1932b22ce3f8ae041d647ee777a494f2c81a16fe66349799bd4cce4c22bb6d405eac69b2ce1bdc7b9341c1a0d581c31dc14e0e0281e2c46e9e50c89074366e20f85f38e151973386
                else
                  if c < 2 then
                    0xc0d249c3707157169e9521b8c6650bcfc72c2924c0cb8baad05db718e5e4ca1c4b7a5b97f303a54256c1a54bea464dce55fc5a9e1081216e5f84ea78161eef749505ceb30007c7d50c95ba04ba7914ea45d0aa8154c830b4f50c14986f09c746a48db1e3922c854c45177491806228b42427a170dc18a44ae5a99832a36f687c498b3849e69d9653b361087bc8def26cbed09ed247a04b366f0921670f370173633bcf6608bb81484a766ad1979fa08b5ee48d652fb4b0edb356680
                  else
                    0xbd8c5f795cd5c5211f4cd99ae33a18257c5c4e32f48e868656c1caad8e8fa6d438c60cba547e792d475adccc6c1e64e959732c80599730605895d3942e9c73492b90aecc0a802abbbddd409b59570b69c1c9adb9507999bea13b1940d98d968dba8ba28a5729cf6de7e60a2d3cb8698c6089cea8403334b56b2db319d3a4239d2829a4093f86457cc57913179ae665702004886e1520e59157420cf5556c13331c2f2d9c5c2708e3164cdfaab0a369f8e3dd8d5c96e26da24e27b07
              else
                if c < 5 then
                  if c < 4 then
                    0xc569e35037d6f01477852ebc4fc6d6765386a19ac4f0642b49f14abd0cf0ad3cd0a4a97270ca2cd6033ae128a681becdbcd5cd0e888ed144bb290198c709ad0f709669236d62b53c2530dc99d2172218f6e39c6d10e89a53542634f53c940d2a391a1132b894aba329b39b704395966e80832b7a1c9496eb73a0b8c197b710d501a31e251b5edebad21fa63acd06fc1c8b05f80a38f1aa7428c0784a32bbf025f93bb920dce54d22b4c076e2252e13942053cb795225f934a7ac577
                  else
                    0xbf9ce65024074916b4edc6f28854ad10db4c022259e0363192393006f013f0791328fc572649e2061487d84a4e5dc97ccef3c4568831854422a7455dd08928715cde1f302ec296bb740009abcb686d584aaa43cd60d7e7215aacb09d3c62255a4371a7669af4a595f959c59f62a1d604640dcf8b8a02048a97b6b3242482c6e7f84a0f05b786d212918ea5913562c9a54cf6e59aa860dd908153b8d981169721397a374d96c16db9262bcb04b8f7348b92d7c4696bbd8f4b28c13dd
                else
                  if c < 6 then
                    0x1c7f285b7de0d12b1441edd835cedb037ef4d8a3af5b27d5daea9ad1931a0b5d9a5ce8a9b30af93a623396df091b5256b28bcd5124cc1c6e198c00858babc5e71a97235a29387318df53460bc21cdc5ce2638982d12ab4bac66c2f785f2078f27ca35827439a239750d88d1ce6483cd6022e1c07dda47d3c06749e78610ca68d0ddb2af5e9fcee813a32e561b940036388db9e0162e812500276dc0b5e36c892f0039a3eee25c09576e39f3582afdd249311646f6259b2842c1e2f2
                  else
                    0xb18f730fa1cd5c2950e0363d5cc996ec8f7c67aa7514ee3d1548d69a7827364ab4030980398292830d45fa09e63903adc58828457bb9d86f07ae34ca443a5ec70baca676bdec6f6c70e18aed18ed60418225ebbacd0c208daa6d13cfce82d0153aa7a98838505f29a879b71782ba187181292850f54d86c46a3263a880f64df2a0d6e197f2a93744ef8424be381b3baecce26b45929af089e8e9c28813e5cb01a35ca76b4d0c61b450235a0b433d4454429a5cd5687437f3a11129
            else
              if b < 2 then
                if c < 3 then
                  if c < 1 then
                    0x91ce97a953b8760e8802b8c000133ad685db81bf28d3a18385f8d64886ec40d88ca8ded67dcaa9d719730506ba65a325eed6e562b976085170a891e373cd4b8915a09c163b0ba92c9582526c2eb3b6db6612c14b8d76ba0029a08ec47b724aea9d4bd91420198c611b1793a37d4937673333f0fbe7cad8730c9e25cee5109e88b61eb635235915cb5b1d1ef00e560e3c922bb5c3a1c7ee6a2c2993234fb5543f8efba5344023588fca128433ab4d6ec34b3d819339fd83465c0b65a
                  else
                    if c < 2 then
                      0x956b38cd8ba154b29976680ec3ad17836ddc946d492d8815288273ec0057a8a18698c2f71e62cdb71da3a0d8743b934c40068be099c60e6c816c7e11bf64f3d8a328d47502ef14ddda616e0d59197e6010dcc735a5d1e3136e60be2ed66875f9ad84a405731e5ba872ce0688041bc6129706088cb894b5d8e899b0bf24d7d6658e222990e6a5b0a5d113a640b2cf07c5967e08e96b181e80225d94f6ed8404306e6a29b388c1147a77a92150b458528817c37c168ca3c32d36bca48
                    else
                      0x64a8ce8e6c5d32d054664b5481a97b35ace9c998079a509e35c353a863678e60d78d02cb562f3ab83cf7d456d40054307a2669e80c4a2c24f68fac2f25c2d07ea45dcefcf0b6deabbee623b5d23cbb130bbc4cee5cbe7cb4c6c75705f07aeeb3ce92dd04dc876447dedee8d66189370883ebd6c33a8fc9456c1ec38abb940d53014ae8dfb30682acc015573d33a810a144d6114855a8cea01eeb4278aa0af04aecd2b33b95e0abae87573c12033a9357aac575f00afb465430cc1bc
                else
                  if c < 4 then
                    0xe9840d4770cfc2d7ac316c8938b375decbea941cf5a526c5bc3aa1652f282b3650bd84f9aaee4d9e1ab23b9eba5e0c5f72da051f00fcf09090a68a944ba310d2da9d1f12e5bdec6386ca66d9e6c85320fce3658b9d554c31459b7ab50becd91f8eb4c1bf3dad822c3441de74e0762486f44f2afa664ede12e0c4b9e0a99055056c06390c08c6c7a792c186ac39ecfc2f9192f781ddead4bac1ee16c33c8a23b083e4c26067977934e22585d3c6031b4cd1ce2d769cc8988200f185a
                  else
                    if c < 5 then
                      0x60bd428c6d251a160789641edae98110f1911d0c5ea2b0732ceb136e4c2e62839676081ee750198b288589e202685941cf7323e6152b75a3b3891eeb82fb84b2ddc1bbae040c47a6691da0d03af6eec7c019e677eccbc576d2926531b891528601de17071be69f5a6f12cb12001782642346a154d22608fcd8b44df0cf3444c718b9d41738008a6c20092c2815665a29ddacb1309b0fa88f1e840e8c9ca9b7b2c5771ada4d9f10d0adf2130e646b7c162220292a7797d765e224209
                    else
                      0xbaac343807339c2f040d3281cef89b841ca7cb4a9898aa85cb0b670acb23eaadcc02b77244160885da2a676b9a4d0573aab8aa0549e721caf1ac13265d3df7e0b45af3ae611c45f8af5497b0e89a14599d25cc2abb96cad0861706d189e2df37ac3975c1b17b62c32f3a86ec82b8043ca221aa4af23f37944742ce3f8dd9cd6a98646c52b84bc125080eacff2f202e7b3ad04344b5ce71734eb3b0976a9378493c79a4d5e1be50780c33e18c5bdd490adc16b2bc3d8025eada38852
              else
                if c < 2 then
                  if c < 1 then
                    0x91c76c2f37c11e1c4a09201a44a869c85f384ab8f32ecc5a209ed21da770567921cc7ad32d108b907b0d3440cb4200f1621d88c291222d2ca08365e5f3236a1fa70b4a7c15539aa385052b7acf01b56291b666e5d1e8f8e0a892447e4090b933514b0e62253ed6537778c783a52e7df0044d8f684c02c643b0b2de2f01966ce9f5f823770d4f0a8e9fa5af5b8498a7a291542d4f75d0f96290d45c93727a24759a9b672f44105f15a64067922dfd1b13a1f88e9590d7112013b167
                  else
                    0x4c6b1e1ae15c5878f873006556e88b9c9d8a2670cb16ca88de2f75cd10fcba0acc19944e505178bc239a65ca290f3f2232e066a93216cbe66bed21d206df9831cbaec454206be84af1db4d3caf374acede8e5e5dfb16529f174bae2116711b5f09b09f30b0e9e62846f7b046cb139e8204fe050e11525dd32a236e509ca2bcd32f046f55b5393c94f2f79902fda01e98abc76184b427908f29fb3dda82c7225d66e1ed15cd6f2af4b510e4dd2ef968a1b2837430510400c6a2e049
                else
                  if c < 3 then
                    0xd38c556d96a21753dfb2455d5cc98c55885d013985b54dad49b4a8b4b693d192728657b60cf60a0d224689dce621972726e0e25ba28a69b451b6bbf3b33f0e3d78580ad7de0f614dea801428b23aaaa2c9b17d434324465b35e705a6783311f1691d3a02eac143a5f5b9219dcc1a2d02ed9f0a8b2ba0b9dcdc3a497e99365e28f60bc5e7b8ed1d6002eddb0d727a7d1f94553cc7ade9ae4e9a97ac4a1fbd81aede1bd70a33d7670a8258fb8f286286e914d9225309abdbcf77e0d9f
                  else
                    if c < 4 then
                      0xe3900e3fbe7cd98b97242732e6ca1c54702675a364ca17918abbca013ae34434452b59b886d01c89c8caa801ab6553eba50752d6950e883c21cb8a7280ea8a767800971bf05c71909dde4e7053e9c77861074676335ac58ee85c224ddfb44354c12700050d97be21af6aa385d69112570818474c208d162c8086744c0b4518b88ebe35bb924e8d5ecd4668c11cad06e4cd952f0edea01f9b917d5bd48d1994f367321f936297710a4f744ce8a0b345c52b75d2525e11913b3a10117
                    else
                      0xe2fb7624929f5610ec5b92c66165bc099962431859eaabb2a2a0d80494b257746b084331037ae189336674278197232431b05c2ce4fcceb6c49c41b41f3e89de343b0fa71125a3963fb7996ccef9cddb51806b5312bc13ab75464300d8f0ae849728ab2a46b5268478980c1d5fc6ebe0f5f73f61246c84a15156d848b9f64ca5f8e771d1182811868d9db6331980dd1f9788a9eecde956eef0aa6461137248645e3ce8c0d694f00f2cc86ed9e7c778974f55abfbdcc0d038505d0cd
          else
            if b < 5 then
              if b < 4 then
                if c < 2 then
                  if c < 1 then
                    0x7705bac65a751080b44e1e9312da13e806732d974062def94cacdc6e221a4f7cd4e927f8a7a8fa5f15b7093d716356c73b59931832bae559936d695da68950482ea66fa06164249260ad48f33ea025735eb479ec63a5c15cf7dbddeae563c3fcd159172d85b0de5c89aca5a97fc573b3b337a9a5a49c277a3b11014ac2cd512a61c5e58f6666dd6787fc92f46538f65dec551b3d01e9cfa24314b00400cad23851013663cc4011934237a3c6f7ab85965629e517168115ccd10d48f
                  else
                    0x768da431aa77876cc862f3729c5c93ac51704dbb8832699724f160844c451cd02185b02d4abdab7e16b78da327e9690cd2c95701579e042340ee8b391efd5dc722446db713d16153ab9d3465f028eb759a05d2579e148b9a9dec7c88f69594b4e2b041112189b67d2f40d72b620115b1caa66b2135a8a08c6b702d5d89c5903097be1b15832ceee0697a82d302438159a5c875688c7257488a3ae177d5f63501b317e23d54b6f5475e92c8d9097ca4f790042aed4002d4cfa9caf0e
                else
                  if c < 3 then
                    0x96b1a38236d86386060f1042d7ade8093e347fc908b4a2544d7e482225377d7ae777328a1b89dae0c63ad0fda329e86431e7289c39986f8202a379214f019212e4afa246e3834d5331d8e5e35581cd1cb415d9b0b178b51b210d917728e9a329c470b1bfa03a79e2cbea1a258a09f95e935bb2cc474396bb3d97a9e295b810045b926a5108c80fb4906e89934b344cd85de6224afc0669acde0a33132025406997b718e7dc49d1c724af03d50ef15165cc72d1664d7d9af2183979e
                  else
                    0x4e04099f02593d59fc3342219247e584149655bab5ce8164c9d6919d8d02b1e68a0b09cddfb7313dedca024072e21529c4574cf2535b005d69a9d6db60f1d91bb75c88868ac6541c756e72a282ccd99399b2ee444456caeb9ca3a64da8ab5a7871375d7c48779a5306264e757742de5fc6f52613d24d96a80fad16e25224ac4b438d02bbed32b66d2796ef8e9ca66da61372460488dbe0fe744f36d5575a723b8e47ca650b4cba0ad22316ad212a5175d7277e2072bca6ce3719cec
              else
                if c < 1 then
                  0x398de100fe1c27a6bc28c8bbbe39e195fec91036a7ca086dbdfa1a914201af06bacfb4eb98d8620243242e12bc39e2fb66c8fc086c9668b9e0c6460faf1753748b29046c181613359d5c27e1fb971e2d9b78cb4254d45835b5a14b044418ab34ed5ca61761961b4a1caa69c74b84e941492d7d8406ed65534ef8aa06ec5c7d1530db30a6bcf21e61975a33131571e3009cf8a83ed156f16f0f4c0da20f81204768baf3b488f13c7553c3d0a95cac66ad0436db6d3e44093f227626f
                else
                  if c < 2 then
                    0x1e1af3f288f12eb763033d0a590df412e34e6979f966238e42d07d556e262ecc4253ea31b634bda64589da1601e97c16691b3273e64e8a04c723bb87764069a591be289903ee8e7e99ef61099b2d47243c57a9877cc55c830e144a8452ab823618bb44a3e22e76d4cc4fc5019f5540187da2b52c2b26a06956148c758367a2d6cbe228ea70911bf26db457b60c33c403b999c6081cf837e4c017ddd08405dba12401e050d5911f07c11e517372a41eee17466123b114192dd03e71
                  else
                    0xc59572d87ab34b85823b8a9a6c331807710e79515811a18de0002cbc17b256eb56d29dcd0e7b6309481a291650227b3b08ddec01bac99f72dd8dbc2076bd8c6b449b0c499b22133206cd588874364ce04a6556dc6039232635b95e66e67ef2c8e50bd779350d39009047454a7e352d02b41e698432c1720250020482b560c2944e6481b2a735610221d140b5aef31158b5bd534668f85e506f4a042829edd36b116aaedf22e1b5f94b661a1eeb4d78ae5584f52a9f0211073e377d1
            else
              if b < 6 then
                if c < 1 then
                  0xa4be67867604ee5ba50189347e1d95b220a9698e863b1eb144864666ac61546aae157386f17b2984a4ab7b7e118a3a2303b88a0c50a684642f348d1d5e51608d5a72d97811cb92e16ad8926fb20617cab98943884afefa621d8b32189e71a07c4672a20e554cc7cdda7ebd1340b2bb55adcfac85dd4de3526461b3ace659a6e1af04665b64fb45d216e1c1b10e7307bb507e0c0239ba3e988dac95adcb40abc6632bb8e7555f789d71da89520cdd14c64050ca7b28e8c5bd7270ab3
                else
                  0xc999c226f25d3c0924b30524b6069e5719a6190d5dd9259b3f5a481e10fa30bef3403e8f4f78d572e55e49ab69b6b8deaa2085d263daee3ae2c78d4f8c943a5d508e3aa41abf9c11b53aed820542a8162df1d1e542a35ec0f0ea59a57b1523aca5f93735003c6a20801489e13518cac8a487031ca65777f4a400faa640d82b77b9e8f82f26300724135f15926cc6ad918461a97e0f137db4963e53df1447403453f0d52caf8b354458648f3766c21cd29d157bb01a0a7044eb83aa6
              else
                0x1e0d95575446e2b0a4b6e4e62d0e5366dd16ba1b782fa507dc303a35c827031ebb4270036f90b5cf01600886d23fb36228a8a4d8f36d6fa0586f8df38768b7dd78a80aab4890c8ea1d166fa511fb626f2504c9120f38413320d0c5404ee9d1cde1e43925c38c5f8e2662d7eb82e81ad5dee4bdf41bdcd1edad3bfb35ae10d9f063a4e2aecee065ab6adf2cf93c027ca6a0f30d7b65384e2ae6cf16858b37ee64779d021dd8ecb05dbe979289054aef98d908c3a5a33a066a418282c
  else
    if a < 19 then
      if a < 17 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0x53055390f5f1d42e9e8d6e746d2d166f1b02e0ece9e83083d774dbae4edc5db92d1ecc22d9c418b225a8ee60e3bc8ec9cef40d99d9402e2763d6d0134603a73bc61eb871f65df4766839693ddaba710723324894c84b65efa1f873228a017c6198102dd3662adad4f19cea034fb64e9786c27fc627c43ad2be4eb4600b48a793a648ee1d432b138508d69d24c314fcba4647de78a19bc236a88f0939e4adba8486d6c9167bceb3d66402a4425efc04001a2c7e6063a67c76560d237
              else
                if c < 2 then
                  0xcb1ee48e140f4638f10fbafba116b3e314ea5025525b7b3a1c2c402100d37f617495fe0b71cec1b439a12263aae6fc2d360e35bce35f1676171802a32c33cf05a0dc3eb82c467ced1a2cf40b5243d12987398d52cdc8f849f92eace5de69ab048e0398828ee0ce1b4a0d9c891896c5c65be59a01c1c3a1dd56e36c0728d5226cebdcd091bf9f1c8a5b27dbc0189870ea2979c88607d5de5764902315f1189e1ad2f2a393e905d1c0003391efa409dfa4582eb325dbc7880fc42f1d1
                else
                  0x55c26c047e98d5262d08a99a28fa10b48843e7429951f584d907984a693000aee4bbc67b00d9b2009ca1c8ab637084ca68757212aca77499ded57a6726a648b376113421dbb0b057e70f06987de008ad623125cfbc54aeb1ce70862ab2ec09cfa4f77268fa06ce80953f6be8405323a1b3fb0a133574c541cb40e0bac24c9ab947136c4727a5bad9c99a0bcf18507a7bf168b8a5a73c15e369b1019c575f0d0d1c35224be574038726279ddd466e43a11e7aa359ae93f8c6bda2b26
            else
              if c < 4 then
                0x2e0889ded85bdc985152aa37ae9284d09e493ec14b582e9f6d67267cbb9209cadd91eed9885eeed03f04365ae00dd2bc561c7881fe206f02e406624ace3987b8d4c30c73e84f4c2f887af3b50b33976555421a513ca8484e8e31f19ab774d31f7e386c3b7e5fb5b44cbbac79f2685705dccb2e2c233f25aaf0821614e829a5117a4b94a69ef172d315bc33a529c1ac5b8324cd970971d2aea1a74942984cfb1857a20765d9bc0af7388dd0e5e3db3e2dbb28fa6d9746d9464ed5548
              else
                if c < 5 then
                  0xcb2e699366a4117b5f5c486d19dafb7a290dcaa25538b66bab739c7c9a223f882c4d623a995dc2992c9569837a25c2d781af34c5be34b2833604f5715d705e3fa934b44399d5ed04965d984aa81c91c90f24f2528934cc9a331604133723a66c62dec2cf5d42c73813bc245bb8c796c06560ddab1f8a4244dced1138f4cf6bcb540725d912b6656125d368bc13a462f868432213c89948824f43a6547adf1c316be1f185f41991ee926557c79b1ac6329ebac74bc31ba4eed290221
                else
                  0x52632f7c4c4d5921e8611e4a76ab39ab5e5ed5d5441e3cda30ccf19417689865f775fc212f692f8c8318023ee3c7998ed963e5d8116a8374074c1acd79d35dc081ba3542390cc1133b2b47b312e6989267479399154a1fc5846d9d40c74a20b698a6664c3d446305bc026a26b0ae87af171c9d6bc91357e8d7bb0bb6bd62bb7048229a24e7038e8f7c700b27729d4927575d9e3d01a596483838a48be0a107251a59a2e28dcd47bc1aa7a4ba248250370a39b6eeaefdb64c721f333
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0x71a3c52ef7e604f7e369fb9ea3a5707ec460db761e985cbc9a4b7075189fa0b56b05e858730b053c94025fb52dbdcba54b86aa27961e945e95379758bb54bb2f56529db707988e28414ad2932ce46f8830e1a4a5a8196b553c8e62f9001641e5ef85c9c721b124513c0a9cadee9d1ad78d321c7c8f273549ee031c97c76db27410990a6d70822455280adb2d70cb40c9c50d802e410bcaa476d012f0d23954239e429180f00baa47bef078157c0f65544ca6abe2a602215d4ed3908
                else
                  0x426c7a9b89a1a388a603e6e92f17668e3dc576d29945a6d5365921b0193c989400dabeee4779a1b08e1009ec4d747d142f823555cce3e219aadd50be08529115545c58f0100b5b3078120081c4e28a5f145e9e916774a23a5ab68ea3172a937e36919e4a7e00c5e371b30d3ce34c045670fd51ad06cc2a342457914424b1eb4dae54caaec5a116c50d4c32296715a71a9e84280285b768121b45f1cb442cb3df2af849a63625406b398963af26818fd3968880f396d3884f0fa060
              else
                if c < 3 then
                  0x79d9b085d8c3ccda963a8dd117757938ea90c116f7534c9e59e9a239c920291ea40199ad3bccba3d7baf4661dc94a222b26e19e8d04a7ef6ca8f0e788ca2e90f925332e8f7bf2153b1fb94c96871c786a9bd52d8909d4b27080a5b51c3e2168e1b3863a5307b5419b8e57946e4472fe22ca5c9002978d615b197ef2eb9b7342626573b4cbcd704be38749949259873293d58e8b751e3b89e30e9f1fb92a151623d8a620a61357601d67c881f7503aa8ed52ea751c97006c331f4e88
                else
                  if c < 4 then
                    0x8db9dbd200cb884b0845e69ef156347b7a838782bc82b645931469cc811b93729a05c74408d180478d1365660891d54576eb3188a16cec84a664841531bef84440172539abef29f4a967e6aa81dccbbc41441b404506cb832d1b7d9c881a88aea355db989a950bb4a6dcc5e720bb2451de64173ea74db1e36bc5db16c599e40233a2000bb3311fe3239e8b31a3676a03ca3c97389ad7b31a67d3097c02eb439b5e48c48591315bb5c93e9989e1f9d2b1b6064e97701e35cae165d24
                  else
                    0x33828c82761c5ef6c29ef4a396f80c15dd84b5ed564801316f6a66973e8ce89675a03a9a36732030b9185a99609bab1f4ba16a8997dc1dc2e4bae6094f3419b53e632e1582529681e808226212071c8e94f0dddca9a1c030105295627b22ea6a989c0ed32e5aeb8f384ae73c1a56c4336a82e5c7c2e024d602000c8ca56bc15a1c2a3c57d1dda55a0110b7863302592334e9fa5faaf8787401c7490012c9410283e336b49f484efac1b7ba15f1c57ac5108e1b48f12d63e46c9acb9
            else
              if c < 2 then
                if c < 1 then
                  0xca44f7aa703a2720362c35f0c0ab02dd8e2ad843b63142002cd14c18336b37832cce121a4a6316740df27144fa36b5188ca7d1a102ad32de4ea913f4906e41614aabebcd1c52d38b6d0c180b92c30f503028e6127421e02613193f63792dfab37899872234d1f2acb941346f1c75d1cc98a79f56c90ad0ea5443acb4da662b29654a3bedddd26936800f220aeb0c7328a344fcbb96606e303b4bce5294039c42524450aab6987e1bb73c1bf27d8e3069f6e8e628164e0b0c25264fa
                else
                  0xd695059305f421e4bb9d50505566a57524b7c832e785de9c073cc8652668d763a551fdc0be1866e087aa32b869427e20436a661620822c3218b5d312c72a152f0b19161bb533b1e066dd793aa4df13892ebdd26caf108aea970da092553127ad8a9d021451326940a325492e21ed6af02089ba4ee985b62b8f0ddf5d2721ad63478f80004f1028e49090b45826a6d518c94388b26b0d2869c867779fac001cdd6f39735ad4794d9576dd901743afe0080fb1843c9aa3d4a3b2c7859
              else
                if c < 3 then
                  0xe26e65ba34d798865b61959fec6e66751d0a89eb1a53c51f73b5438af583b27aca171c88247df9dd01476c9f30a636c6413720109cce661bbac19f354dd5e35a1ba9546d8b3a36d9750724a912f128db962013c03d868f49410154d51281f11c295ce65af8dc76b6459f538b761f1bb2f19279760fcf1194c4122d6038e393566d1b4df6c59e2e3e68a822ed633b787aa6a7ab0cc4b0a033ea075bf189b6d274590c8eb9936274cc1754dc75e6e81d4c34af931012cbf87220d93bc
                else
                  0xac1d57eac9200d8c671f1b46bf99de2fad51d4bdabb0d4910c772dd0e526537238111c9be9811731676ce2c4ad7b98288fab91cb854e82a5af8af5e9df7a414a8b086779e2ab14f693278cadebf2e3c792584a122b6506c8c72fa5f66fdf77a1a4c8240c6e6d72392493544f9e445a2aabc3e8ce2616baeae70a037264b7b731e22a3e0e31eacac5f4f5f36b5f4edeef33b2941ac09d8fa21f6b9c8064d4e2b2845f90de2e1964734daecdeef7a4bc4d24d52e97c9f227d185ac321
        else
          if b < 4 then
            if c < 1 then
              0xb1b1226705df4ccef25cf46ac9c392ab0644b035b3a5321c592924dab0b375baece40c6b0c3c566147075096b9176b90d2d650ac1ba4edd3fc3f6e51e78a9060a477d710186160e7e9b98ddca9e1b2719ed2a7a6921a52406c529bab9bf12c75928549edfb26a083de7329bb6d12488dfe38cb56167a9af68d459cda2b878640233134fc047c1bad72d5bcc5dcd9b2aedcd54f55109f175c87b461e0e831660144127269d4ba8091b899148928e865da47bb8aba6c42247ab1d9c7a
            else
              if c < 2 then
                0xbe99f181950d2e52828769124c6e06d3a3d674fc8071138ab619b1211785ee4b1f4e1d880b00b00a2822a3488c82b9ba000cc75339cf5e981f2b6b9c5853b91f7885b320e11895739817d892f2af545cfae0ce6bc93328ab5a64cb541cf1d836bd4ea79323f0bf841f1b6b4b7274f50df9ca70f7c876e68006bd18dc2a459f7838f18ea0c5c2180a3377aa03752c2b2c11e71c358c54ef5ac73593320931d22af3ea3c7aac028dd7329d6855346212a4ed021f0aacd58ca0bf37e1e
              else
                0x563558e67ba15f4580901619e0139235dccaf0bc3635e0cb0dac645527c727bed7641217c128797854b34d491af06f024dfd27bad5f17cf4fc911284f37d51afa0f37213b9c11dc2f12e98a66e75be564624106cd68544681886038aa46e0063d83621c78e71caf5652e74eabf45d3c89c698b0a6bb6b9020c068fed448812a864aa599cd090b03510d3c021eadd1b9ee3c3118a961396218fc8d9ecd81f06bcd4e6140d37bd649469718f2464596d16a96d1d7b344943b2ada1d33
          else
            if b < 5 then
              if c < 1 then
                0x918b6d9f67a40dbcb89d32d568d9f54c5cc524f4b0b2b65a9ced1a7826b8ccf855d0940651d76f20f7b5d5c8f62b52ee5718d84c892b803454846588acf517cccaa0327bcdd98e18cbc85c076bfa3433324606f2a8359ee94c63692f1bd14bb606e2ed39f19a89391f4e8a971299388d131e2c81a20083f05b8d2e0e23e74c9ae05ced072f3d961d3e2f9f0948800132a339529f6d5c270b0bae5e89381d498138bb6938c1cd654cbd9189eb9ae978282e041963676d755ea69421c
              else
                0x115d02ea93a7ae04315ae4e551b8c971a68a836481e351ce2acd1aa2a8886a110fb359245511ebe1bf2b661896d64815d0a302675ddc029c0f03adcb6d9e8ccae0d3a888ab356c5a5049d8cba0065799755f29b55a8ba00e54c9b2a19fed9db0de2278ec13b6c34c5955dc6dd25678636ad316fe9a1350676550cf88a31217b39bb19df41dbdba6405a7e876226b8d0e4c5ee6f1f34acb783579b20d1ba48436b87093059539b16a99811cf0a5d19647f848fc13b08a8e189b8b642
            else
              0xe2ba408490e95fba534148a68d5594298304e5b012b7324e6550850432c43d27debf5966576a8c5eed573313222c4e6d940f131127ee46a8c92d442f4b6d4065dbc644529bd4522ddf52a2b6daf0d5700db247737d2f0622eeb07195619ed792e33e53a67bb1d11b250d4dc48962866798f187ac358c004b80d7c2c35bae9a2037eea82d60435adee274b26a097a59050f0b8b59664e14c2d2cda7265362dd2f9a421ababa18f0e3a74cc2ba9af4695aabb4ac88c728693710d9614
      else
        if a < 18 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0xdb1383863746073cfb7cf48bbe989e0f878a8b5df4e9ba0b6222e4b1b86923a45f7624c62147599a0cd480d5b1da309749ba23cd38711577d6b7bc7be1227c8201a61e4ccb118a0748878cb4b67a154f1a59a4c13b8e02711641e447ca8d716575c53c7d34e51cb46fc39735cc55610056a8d6846a0c59a13933b249e20c79dac5a9f0c72f2d86d853233565f1dcb5364c63f698636b585778c8da5219f3925ecb921f35bb73b94cec06534cd7f701b6873e4ee7a08e95d76419403
                else
                  0xda7969906eb9125baa0ad6f5e09e0d1b6c226a70b90682431f333332cedcf600ff2330b8b1db931d3edc5f73360e369ed3556793ea61fcb40079bca1aa295c2e637d3c25152e79b49ad981af4d94f487a60238bb9a7291156e7585cac35e48d73c57b88c13112ed33bcdef82a99c91779a38ddaddcd4287c19a4e92187b0565bc496c5a4ca053d65c8cc1be8289079689a3419d9526ef564e84d9890c1ac07ceb6a920844d2a67c00a1dd5fb5cd8f12c380476391c7d1dc21b02e8
              else
                if c < 3 then
                  0x2482c31d6a3a6071f918dc4a8d0cc4b7944d11189890d11a6db07854f1c8eb39c5a1d9dc3ec233e3ca3363b58be1e52a8b4270dd36d32668648cf90b160877de494b29ddebedadf77e8728e09dd984b518f3398dd66c188644551f012710f8668e15f00f905abface58192f01c08a9b4598b7ed21399f268cabf0ab8b30a8527a8193cb662de2a34e09cea916da27e7095a45b0795eae8d66aeca01ba3a9a58f11c344779969b0849885e879399cede25c443108b9713c1e7c21097
                else
                  if c < 4 then
                    0x717451dc51553e79242010f7ca78e102a8ae538bd700be8cae65f0023eaa81caf1e823a902b78c4900f2297614e197f7650f1b2860041ba56ae9a1a35d5284af5bb061b258574e1d230f3c68de7a716180eb9da56d603815ec1138cc56f1dadec1dbf336d11f55e9691f7678719ae4631bdd3d9643948b821c63b7b81434cba4eba655a1258b8698eb6e5b36eee9c059cdaea09b7710140cc360d024cf78acd5534d23074a4d87e882eedf494c4f70c2c92417f2b6f96a8b955635a
                  else
                    0xf09d6ab7798a2f959d0a29ad12d6378822afc9284ab566a7826a801e9e42bfa3caf27ea53e42cb0cd098f19732c7c466b4552fac5cb751551a9e5ba0a4045d5af4bc537a9012ed52265bf27399a622281ab43c69d96b403d7eb86ca1df4f625d4f417bccdb1bb0ba741e5e7b376c39d92cdb907f13e1a363aacabcb083e8f2ea4d7655cb080abbdd60ca0b8ccdae1819d746fa972b2525d938c5c76eeb797259f92d187562bd1903df69d8b25cd95c553c35d89324f0699e3108927
            else
              if c < 2 then
                if c < 1 then
                  0x155be594065f812a025a078eea357b16d0879e56963d986ce7a4a260917a9729392a03861a4f2da604f359f6f37ed89e945514469dab32b9c9704cd3a67b99809b0437337bd77175835e94ac3a91a45322cb7d99098e28518edd7020b11c7d10dc02f9d4f95bee7aa2d1cdf6dd27125dda4f1bbd1166c8da04dc3b9c7419adb72763a4dd3eb157b68ca85ae2b9c6cea6a3a603a549d0ee288b98ce450dfef21782c8ad62d96b4da65ce0b8de8648b61769ca839e18ecf4a251aeed9
                else
                  0x3d0ae1ee312629447b806b3cd1cdd77b3ec0bed1a26af51e1d9d89662280ecbc039e0384417b83581273c2ac24279e6cf3cc4a4460d9a5e8746a93e49d6a3560d49a570549319943a4c86dac7178b6b8595260ea2d0298ed2e77c080829ac298486d62650603f2f7d61eb7e74b68ae7a0aaccb98c6167baf5655eeb6e227df75b59f94f90a74f50a21a90a580083882443a8a399fe1da103ef491a1908aab90f91c5e46676ba2bb670c91591531616a2eadda7c22ad18ec41e6f0a2
              else
                if c < 3 then
                  0x66f68a90150b2aa722a9dd0fe1ad9344ed2144ec2397694d6783958cb75d6e7478054c57e2ad033331d9a893793f2d28871758ab07f79cb2625803e9d16781afc4ed884155b262ad049b0c91f66390a76bacabd556e1f4d8eac6c90d9081770ea1164a6a9640a4bdb126d992e436342877eeebb05d9f76863e5704d885ac4b4865310d9f1dfd609d1f18532118a5b1de3c1c04788828e1249d0cd076e0a5b08d32217ed6ec729cf27328d060808e00e3a8af7d51cf6195b8408fbd0
                else
                  0xd90aa7827d5854fa884b0c1362d000a0c88e16062bbd0ed25b4de34b4bc9e45b4809cd065c29a68432218bb1b0cf359326e75fdde673dea210c9857044b5130b187c90dbc297531e049cdb7666aa5a05b34a28798d0a9925534f24ceb3e9a041b6eae7bd11341efa47004333178a7635f0a2d6185f58696fe7789fab7b18850c7935c047b79a9f850164217076e60d9f041473ab7981be65de208dd79da3b6bb0b21e77c47ed96a6ae3b54190756927c73452cc543c12c316e62d8d
          else
            if b < 3 then
              if c < 1 then
                0xda664279238621f2519a185386ac61bc91ee9558aad4d10dd9de8b3428d20f3666a977e3272206d677a1d4ce9c42e51158824f55bd9ac9c5c5e0baea3f5b0fac6b30840579b532402ae74110dae3caa21f2857fb97340fa161076b03e440d35cc551d9e1e8c30594cf05541285aa21c10040272b281a85efe64c103e76c1b0e09b8c93d980be223d56d37426df9d58b8ec633087a2056db800d072351135542d076f98fe49312c517d34d51184ef11fc313a30cc4edf3b00cee6849
              else
                if c < 2 then
                  0xe478172659651ec91a6f25881d661b101d28c52c9b2d3b79b176258a1b234de481f4942b08f220043d342c00a357b6788723253a0f6d6cbd1543d4017336624d8275b871eaf53fcbe8065a8caf576c99b8bbbab2288e6c4b93a564e2fc31ef63440b656ba5b7c9410365e00e775b70ae82a8b9e2d68b06f35bcf3e0d45db48c2823887388cae148a28a09fbf4d677eba5f7df8b96551b161b4f7ca09d5238d10c17bea1e7a5d74b26fe7ae471146bb037e2959a0814839d2b7c32c
                else
                  0x7f4184c10ba78814d92af33bd091d6c6653c3185770840199bc160c87404648060199496095540b8a2828810b037b72a3959920413ac7779f6ca0e02490e8f186af6ea6dc7822a322a25619b38c3becf3bece2581fa7c7b57cdd6719e32e74980c7adea44c9226fe11be262540dbc5f35d8b809ef1de17a618e2ec462412905d74769c3175c460d16a9fbc8a54acc38c794c123d2d39d6e6e6838955d24bc7bd549336aeea3ea9a4b650945ba75d7e385b66c30e6f192aa73aa1e03
            else
              if b < 4 then
                if c < 1 then
                  0xa5205d0e4a84af3091755a629ab1b210b2810d42d7500a769eb0cda9e48f8d7025aebc4b608a41e2aa26079a2911691d30ceec10e6a59b06e961a5bb2623ba7cb0753a95312e5e6086b93ac35e2de309d87a99d95e96ea328e75a6664b80e921e6bdc792aa93ce8f2630aae318da1f95115c4ae4c73eb168d69ed399186a9e48af02e82cb687505b6ce608da9f2ac55b0b4771ea385aa550989c95da1915dc4cdbd6f27dd27c6efbe6fd5aa81cd3af2d1913898b4ac2148476a1340
                else
                  0x71218976994d94d558b86cedd39d217775427157c196fe0e71dc0b780c73e72e61ef87b3af85c686ceb0c4480ba8af340426a76710f53f90cb921c872d83377277e020c572735baa68053102195e6394d49cb7f3bf3976442917b94ca04e63e8821eae6ee0e6c999f898026baa9a7a6cf0ab0d1e69c8e6ccc80b8fb88ee48e67f943baede17ea0d2775769f3ce8a515cd355f84dfb0a07b7b41bb25055231e396d8d3de66ae4b90404579b277564ca2955183c46dc8cece780909e6
              else
                0x3882e7e73d3005c57a626b4417be218ee252e902556959b63e1df60e09754a46f930ae894305302574681ef8b17445247ae4df9a5bec7d9b75c71360a075a734fd32c13e392066103d5df50426522940b73407c9ba44faaea87b079804d0c8aaf2970b3a7d5901e7309da27c308ba49cbaf2654c8e75c64cdb69e59a52fb8ddf1dd53a97e4bbcd8085e62eda016b9b58e9befb3372e662796208a947c74b1401f2c9409a09dab064bf94e1ab5ee336553abc6c3a817809e9bb1abec
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0xefbe82de786b5844e27ab6463d2d78d2e216acede11f43b38afee1b2d4cf77055f86f5b79d186944f0aaccab37d87c07d653a3959b86083b8e6f15ca8b6e9d09df178a5e67664325ba2df3f1462728c0ce0e29e2082538a0310e1876a4cf69ecdc5c9c6704487d1b63b22f28a0a7ac32e16f282f35bbbed86e5a0f0c8c8f9d24fb982d5ae8427b504c6240bd3b7d00ac8fa45379e161082a4ab568eb40d4c87c4eebe9d41a4ee3416a9bdfdb69f2d27cf3753199c5ff0920a08488a
                else
                  0xc76460f24214b64c46c4446ee2f696a518af9265286626189a8334bee7cd7764e1dee30d2e4e5036a2bc107e308d4e6999f4168ba0fab16a168c99a1875928f2f4cb6edd47d04db5caea9e5e66e01263b839a8867f5d0a759268a90ef049b4e5d4c438373a2bbf1812c1123664f1327f960c362443ef67140a161e3843eef32d87d72f32651000d7ac899816b4b103a5834f20bb64c1cea49242f84bb83e16cf54e2385131781753e391b886874c1dc054e0253ae8f51610703bb62
              else
                if c < 3 then
                  0x3317dbf34eebef75a1d2280139899a80c220ef645e29bbb0d3cf0d29fa7b3ea451d338fbef18f29894a38656fa1311fbe5d25e0fa21de9c41e4d1c54dbbaceb9bc9c698c57a39e893d369ba8fd59842dc4617d05b4abf1e1e9ca71cdee9ec927329f25b9165014c3a21894253ce67a3334b37c90cb1d0c70a1e687706a0dde6dcb40f2509b68b916cbcf96d01f8528cdd5b065b7941a46290dc1e0f906f3b4ec575e4ea48a8455d0ad6bf78540217d39f869f808b654ef9a4af6a68
                else
                  0x427809b809d95dc72d2fc5624c2811865cb470e0cedcc2a53d8cb65dacd8de1b143239d9835b01aa4bf823435534b3ab659b2c3525772d459f0712f4370493723efb502e8e0c10e1222f190b9599c500f81abd384e9ed0f2998c808a5caec224bd48930d74412bade17cab07380a062fc02ea5b2560d91f013bd4dce0c8e0ae2fb909ec3a40952a9db9a8409b03871142786ef3684ba5d5aa12a5ac4dc89a44c06d970d23968ce9b7f2c12f313860589751b26d258e4cb8e2a91b94
            else
              if c < 1 then
                0xaec2c8d9ce750fcb2108a3ca50fd2a20f6ca256e2e1445b9e9e626b07377c5a5cb1fcdfb630e166b3e9d9c04295b50f788e6e1e4469f7629a7b443c0538b03d3c027cf1ddf241184baed45011f004f8e2d632d5517879ff0b4f57e4b045888354a87537ac687c858a99b9670da96cdeb11171ea72a00c35f5e174a6b7bad00f5ce68cc25102e82337d8d9e43ec7695f621243bab3b532bca9381422f861e02591d9e92f34034adf43f9a0e877025c241e2da4ed885d633da4b93b32
              else
                if c < 2 then
                  0x7974b98b15c3e5d50c849db1544dea6d1c8a88967db4bb9cb12156d5f0258457be79d86d47644a067ce2833f2e62b9461de261dcdb4afa29c7874777f239f85f75a4c66d3ea50322eb0f6219048f297d64c434c8552e34ad485d87961d470b1f0fc98814596a333cc7a1134ec1bc39355c07f0bfc3c61a823b2d3db8cf9b5961fe9c4cf25704c10bdd06273b10930198072d7b078f648e030d321efd5caf3e9252cab64e0dd3db7e7128cec1392ce154cb932717e02a505ba4cbe2
                else
                  0xd56bf85e6d5982a0024f59aa6b41c120601761115fa1a465f10ec63e74f9d6f877e598db43229a816093a3301c262d016bc65cf171d683121e5117d6e65c6764450ac73a41e8433661ee5d753251b2932629c98c6fa78e009e5717b6790f231e2b917ad346a343688c439806d6f9d357a5154ca51c9a0dccf1550d4b98f9e5f1ecf02bda948705324c5ab0f793350f115b7d5bab9d23c2fde0a0614e5905b48a67474020d2d205c0f3c6263f859c6b4929f272d15a63510986c439f
          else
            if b < 3 then
              if c < 1 then
                0x8dea47a70ed4230ae648e4f485f2d5d8433ce08a009bc8fa2166efa276b70e6bc4955b1a4a89661551cc665cf23f3e7342c206a276bc8515c39f2a5a25010d0d10dc137647cc19379de95a4a6dd08b5767d809458d68c2e38995e555fc963f0b1a4a07dd904b2f7b9f77bed276bf1c8a453b47b8b88a08f8c9fa788a998a049ae72c7967d93d0ad9e24ee36431742a9a8860c084176d139bf93933eacfb4d4c53516ea8887246925bb535f8f4189b61ab03837140da32eae21e8556
              else
                0xca154c59e62e8ef05bef08132a206514b6cdb3be4139de0734c9c6860eed22ee2e7462af06f276a57a4c7832537a145cc2a03a486213c6c5b8667d3858bec168fc36a909a63a4706452955ab50a84d0016bc21f622e6f7d1045b8c95435f42b931745798815f959159dd302bb0ed0695d039ed012cd22e179a5a570aac384c8eabe8832899869d8cdc20591f21052a71a61163bcc9f14a075986d63703ba34d9a16211d7e963b3e8e23969e32020b21e9e54d7597c85ed8ae251e34
            else
              0xe25046a773c53af39d3e3414d77a751f76a725c1fa9b623c18a11a33803b27a2516b5ced172d0ad4549363288c16ad95b2f7b62463de2c98524d293940552c41fb52cb1317e7322f86ea2c64021c067a24bc214318db63b082e7ed541358ece0ce826b3b8f3080e9de02735d4a5948300145ead42b2ead0398c2c442ca15a69d455a45adbe3b9f4e0c666f259742146c0eff081f7be0593df0a4b8222687f5c2b32d0731a351b77ce9b36f34ce0a8b31f0df518c9a5cac1989081e9
    else
      if a < 20 then
        if b < 1 then
          if c < 1 then
            0xa7be441c81847837c77ceb8d7f1946f084596ce1a14b47f366666fbaf3f6b06b202bb44f0aed141d21f66dc0ca82cc3b855e7b9a03e83f56c1a1a1e9ca31427632b774f069bc4ddc3930e06d57dba0e8978730f0b4e6a26620e4a1fc32623034e115b13ebcc2670ecd4aae5e7d629a9ab7376a1ee6e690f9288d350d508a6f8e286516ade4c03caa2dc9e072886036cf6d348e792967e60938c627cba35b4be32f201f586021e5f204f9e9d84128181c22333c5810d101362ceca31
          else
            if c < 2 then
              0xa46209cdd156ae216ae88db4eae208776bd0dc0063f0d24aa7284f9777f2ab40d18a968c6d36043896ebb90375c3a253b455a15555de8234b9367f2182ad69bbb662519a706d7b8d0edb4d61178b7c51dabac10b2b629680acdb5d9644a018b776c0750b24a92fcbfc6ac6401d26e20f2b9ca5d3cc86ecb5a2a93804a9097e541c531af3a835741067e0bc1a3046171a0ce3758b5f1d7274e471aa0c9b5ec8c867f360ca043d2cbc78f58b91b503a3cea2abcf00336d4ab32b06249
            else
              0x659c6311b8d0deabe9289b318bc7a81ddb44155414e746d3411eca037c0898fca6d17cf2670783e20c4eca318e51dc268e9914161a87a6d907a479e8ed525071702de9b011bcdb8d16805c40ca63e9c2c398fa51529d26c48599ddd49ddf30047769a8e849565eda6bb6d05129e1f0c6a79431b33659078aeb3cc52b5bdea6c19c7782d2f3b62c3e95af857e689a390240ab1423b9e659bcc0ecc141e194db9b98445f9185e284700a9f1be138e5cf0978651f210c4086476696597
        else
          if b < 2 then
            if c < 1 then
              0x44e24887c6ac5071c13777c01cca4e3e5be41a9d02748f29d481cbab0aac7edcb512bbf51ae2d60945a3178889b6cefbc6856ac40e18d671763a46c3b2edae0fb4e887523671177753726a3901988b915c5af790cfcadbc17421a065ce0712282ade1b2ab68c2c27a13824d47ae2a2686b035224066a1c54b5242354cb88e2ad5b8949f8e46652c105b20c004f057b815bbc71d991a542e61ad5bd158b4e1165eeec144972e5845224cd90535c13c1424c2cd51aaf90f942a58114b
            else
              0xe5405d3ef74171a585cb247564859fce2db07279c9ab0d993f4e83acfa9e2efb7766c96b770d67c8b2672b9e1da1042c1afcd5396cd90488427f20112b52103545de7101232ad5488747c68df2ecd4b7b85c416430e865c5f9307ac8d830387051a473444978078342c7a635d49b8c92de2ed4fe4051c8501f8a17527166458650a1112e70357bb332d4dc2a028345d0374c6ee6a44bcd775985a1c241b68f1037437d7e708543ed071a189dcbb03ded27c1951077a403c1ac8f4e4
          else
            0xc7336e772e4069d8292d79a9a2c70eba84f5d68a35726492220310dc03483cda15d95bd09ec1dc790907624d9b1834d862345be90d68b6fed984d3e32ad2556140103ad58f30d46e6a11225af36de9d02f7ade10ce4294c6200456aec386c1ba8f20304de8723f1a02975a84d43b4256fd0993051d8a26b81625b0ef77236d45994bc3db9619b66efd1aa576c33b259cbe69ae7d0f3b7f2870bf1b0ea86ecead441e916ac38812ad57452f005b289723c7b288d38f3115952df336f
      else
        if a < 21 then
          if b < 1 then
            if c < 1 then
              0x93622bb68f4c8335746c9e006301a0b28f68e8c7c096b1dd728c5a5915dbe46ed3cb1e42191bc89a67545b26dd5559e84749cce9229bd3be3698639b925d3e9ad00bf9e2e4ec77c5af6099d5d85afa0488b0bc13967a7844a470f6a286c7a090971390ee748e8f31742ca2bbe6b9ecfb6191c8b32dba7c7c45382309dd537bd32eadb25cf8a2975721a71c8edb277f53321ded1d80dda99dd49fd5f29fdba69e185c1af248a9e482b16e14ae619de7a542a240e2a48f20580cf063
            else
              0xd7225bba1792cfc4d669292874644189605416dbe1466a4f0dc47c9d3a17ac0c90094ae2251bed133b13e743de5ae73cf1d08bd179cca694d1a1d139e7a82bbe3ae4f2aa38a77d78639d405338b9e88aaa8f62b0d7632521e017b1432bb4b24d38a1a9cd1f25da17d77157a6ca60c1431ae89b5b9aebc1d71c002f4610e6053238405d80a6738220ae2c9650ec20f98b9a23c2048b1f7d69c836befa1ccd2c99d4d030741a4a0826f1def75b29b96839904f2af0be91459750ebe6e
          else
            0xd3741115beb03214a672b39286c2b3d5476917b5efc48de6a674a90da607826d73c743b8c38992d8952c319e95b584acd700883e11d3ba52d6d8e25939eb1998e3cd4acc4095de479b3c7c9e0913670377dd0264cdeb4b674958ece52f46736e9a7564e4a4951ded460d07c6c567257aaf17c67c0d31f32d5c16d5cf2f36131106dc23f7ae3517ba6e566b52dc4d9e3b8e66ba1faed7738a06df6edeae413ca144e1a011a16a7811336846e9b324d1092663788fb1f7ea494c54e2f
        else
          0x8a75c3e225b45c746be27990a420f18bb23691816c5e409008f3a6b409f8de8c02adc62530a8a02c2a5c77372981b673e71b3402ce0314c57c6acd45b952b713659fd0b5a1eaf65ee196a4e6820e0823a5efa21f01aacc62855106a6033b3f037966fbf2de6450d726aa7de8659c85bed967c899c73ca48e6da69e97aedaf182c2e9ecc527314878b621345d4a1495c711c6ad1dd6ee26f512c3a7950d8d8a20e35d29d338c3cf2d819103ac0cea088ea8bbc1b3d5c2006a2d88dda

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 5376)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2688)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1344)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 672)) &&& 0xffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 336)) &&& 0xffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 168)) &&& 0xffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 84)) &&& 0xfff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff
  let x := (x ||| (x <<< 42)) &&& 0x3f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 61 48 63 4398046511103 250 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 54 :=
  certifiedLie 61 48 63 4398046511103 250 pick data valid

#print axioms TasakaFour.Packed.N054.iso
end TasakaFour.Packed.N054
