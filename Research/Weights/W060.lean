import FourLieCertificate

/-! Kernel-checked witness for weight 60. -/
namespace TasakaFour.Packed.N060
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 24 :=
  if i < 176 then
    if i < 88 then
      if i < 44 then
        if i < 22 then
          if i < 11 then
            if i < 5 then
              if i < 2 then
                if i < 1 then
                  ⟨0,1,0,23,rfl⟩
                else
                  ⟨0,1,1,22,rfl⟩
              else
                if i < 3 then
                  ⟨0,1,2,21,rfl⟩
                else
                  if i < 4 then
                    ⟨0,1,3,20,rfl⟩
                  else
                    ⟨0,1,4,19,rfl⟩
            else
              if i < 8 then
                if i < 6 then
                  ⟨0,1,5,18,rfl⟩
                else
                  if i < 7 then
                    ⟨0,1,6,17,rfl⟩
                  else
                    ⟨0,1,7,16,rfl⟩
              else
                if i < 9 then
                  ⟨0,1,8,15,rfl⟩
                else
                  if i < 10 then
                    ⟨0,1,9,14,rfl⟩
                  else
                    ⟨0,1,10,13,rfl⟩
          else
            if i < 16 then
              if i < 13 then
                if i < 12 then
                  ⟨0,1,11,12,rfl⟩
                else
                  ⟨0,1,12,11,rfl⟩
              else
                if i < 14 then
                  ⟨0,1,13,10,rfl⟩
                else
                  if i < 15 then
                    ⟨0,1,14,9,rfl⟩
                  else
                    ⟨0,1,15,8,rfl⟩
            else
              if i < 19 then
                if i < 17 then
                  ⟨0,1,16,7,rfl⟩
                else
                  if i < 18 then
                    ⟨0,1,17,6,rfl⟩
                  else
                    ⟨0,1,18,5,rfl⟩
              else
                if i < 20 then
                  ⟨0,1,19,4,rfl⟩
                else
                  if i < 21 then
                    ⟨0,2,0,22,rfl⟩
                  else
                    ⟨0,2,1,21,rfl⟩
        else
          if i < 33 then
            if i < 27 then
              if i < 24 then
                if i < 23 then
                  ⟨0,2,2,20,rfl⟩
                else
                  ⟨0,2,3,19,rfl⟩
              else
                if i < 25 then
                  ⟨0,2,4,18,rfl⟩
                else
                  if i < 26 then
                    ⟨0,2,5,17,rfl⟩
                  else
                    ⟨0,2,6,16,rfl⟩
            else
              if i < 30 then
                if i < 28 then
                  ⟨0,2,7,15,rfl⟩
                else
                  if i < 29 then
                    ⟨0,2,8,14,rfl⟩
                  else
                    ⟨0,2,9,13,rfl⟩
              else
                if i < 31 then
                  ⟨0,2,10,12,rfl⟩
                else
                  if i < 32 then
                    ⟨0,2,11,11,rfl⟩
                  else
                    ⟨0,2,12,10,rfl⟩
          else
            if i < 38 then
              if i < 35 then
                if i < 34 then
                  ⟨0,2,13,9,rfl⟩
                else
                  ⟨0,2,14,8,rfl⟩
              else
                if i < 36 then
                  ⟨0,2,15,7,rfl⟩
                else
                  if i < 37 then
                    ⟨0,2,16,6,rfl⟩
                  else
                    ⟨0,2,17,5,rfl⟩
            else
              if i < 41 then
                if i < 39 then
                  ⟨0,2,18,4,rfl⟩
                else
                  if i < 40 then
                    ⟨0,2,19,3,rfl⟩
                  else
                    ⟨0,3,1,20,rfl⟩
              else
                if i < 42 then
                  ⟨0,3,2,19,rfl⟩
                else
                  if i < 43 then
                    ⟨0,3,3,18,rfl⟩
                  else
                    ⟨0,3,4,17,rfl⟩
      else
        if i < 66 then
          if i < 55 then
            if i < 49 then
              if i < 46 then
                if i < 45 then
                  ⟨0,3,5,16,rfl⟩
                else
                  ⟨0,3,6,15,rfl⟩
              else
                if i < 47 then
                  ⟨0,3,7,14,rfl⟩
                else
                  if i < 48 then
                    ⟨0,3,8,13,rfl⟩
                  else
                    ⟨0,3,9,12,rfl⟩
            else
              if i < 52 then
                if i < 50 then
                  ⟨0,3,10,11,rfl⟩
                else
                  if i < 51 then
                    ⟨0,3,11,10,rfl⟩
                  else
                    ⟨0,3,12,9,rfl⟩
              else
                if i < 53 then
                  ⟨0,3,13,8,rfl⟩
                else
                  if i < 54 then
                    ⟨0,3,14,7,rfl⟩
                  else
                    ⟨0,3,15,6,rfl⟩
          else
            if i < 60 then
              if i < 57 then
                if i < 56 then
                  ⟨0,3,16,5,rfl⟩
                else
                  ⟨0,3,17,4,rfl⟩
              else
                if i < 58 then
                  ⟨0,4,0,20,rfl⟩
                else
                  if i < 59 then
                    ⟨0,4,1,19,rfl⟩
                  else
                    ⟨0,4,2,18,rfl⟩
            else
              if i < 63 then
                if i < 61 then
                  ⟨0,4,3,17,rfl⟩
                else
                  if i < 62 then
                    ⟨0,4,4,16,rfl⟩
                  else
                    ⟨0,4,5,15,rfl⟩
              else
                if i < 64 then
                  ⟨0,4,6,14,rfl⟩
                else
                  if i < 65 then
                    ⟨0,4,7,13,rfl⟩
                  else
                    ⟨0,4,8,12,rfl⟩
        else
          if i < 77 then
            if i < 71 then
              if i < 68 then
                if i < 67 then
                  ⟨0,4,9,11,rfl⟩
                else
                  ⟨0,4,10,10,rfl⟩
              else
                if i < 69 then
                  ⟨0,4,11,9,rfl⟩
                else
                  if i < 70 then
                    ⟨0,4,12,8,rfl⟩
                  else
                    ⟨0,4,13,7,rfl⟩
            else
              if i < 74 then
                if i < 72 then
                  ⟨0,4,14,6,rfl⟩
                else
                  if i < 73 then
                    ⟨0,4,15,5,rfl⟩
                  else
                    ⟨0,4,16,4,rfl⟩
              else
                if i < 75 then
                  ⟨0,4,17,3,rfl⟩
                else
                  if i < 76 then
                    ⟨0,5,1,18,rfl⟩
                  else
                    ⟨0,5,2,17,rfl⟩
          else
            if i < 82 then
              if i < 79 then
                if i < 78 then
                  ⟨0,5,3,16,rfl⟩
                else
                  ⟨0,5,4,15,rfl⟩
              else
                if i < 80 then
                  ⟨0,5,5,14,rfl⟩
                else
                  if i < 81 then
                    ⟨0,5,6,13,rfl⟩
                  else
                    ⟨0,5,7,12,rfl⟩
            else
              if i < 85 then
                if i < 83 then
                  ⟨0,5,8,11,rfl⟩
                else
                  if i < 84 then
                    ⟨0,5,9,10,rfl⟩
                  else
                    ⟨0,5,10,9,rfl⟩
              else
                if i < 86 then
                  ⟨0,5,11,8,rfl⟩
                else
                  if i < 87 then
                    ⟨0,5,12,7,rfl⟩
                  else
                    ⟨0,5,13,6,rfl⟩
    else
      if i < 132 then
        if i < 110 then
          if i < 99 then
            if i < 93 then
              if i < 90 then
                if i < 89 then
                  ⟨0,5,14,5,rfl⟩
                else
                  ⟨0,5,15,4,rfl⟩
              else
                if i < 91 then
                  ⟨0,5,16,3,rfl⟩
                else
                  if i < 92 then
                    ⟨0,6,1,17,rfl⟩
                  else
                    ⟨0,6,2,16,rfl⟩
            else
              if i < 96 then
                if i < 94 then
                  ⟨0,6,3,15,rfl⟩
                else
                  if i < 95 then
                    ⟨0,6,4,14,rfl⟩
                  else
                    ⟨0,6,5,13,rfl⟩
              else
                if i < 97 then
                  ⟨0,6,6,12,rfl⟩
                else
                  if i < 98 then
                    ⟨0,6,7,11,rfl⟩
                  else
                    ⟨0,6,8,10,rfl⟩
          else
            if i < 104 then
              if i < 101 then
                if i < 100 then
                  ⟨0,6,9,9,rfl⟩
                else
                  ⟨0,6,10,8,rfl⟩
              else
                if i < 102 then
                  ⟨0,6,11,7,rfl⟩
                else
                  if i < 103 then
                    ⟨0,6,12,6,rfl⟩
                  else
                    ⟨0,6,13,5,rfl⟩
            else
              if i < 107 then
                if i < 105 then
                  ⟨0,6,14,4,rfl⟩
                else
                  if i < 106 then
                    ⟨0,6,15,3,rfl⟩
                  else
                    ⟨0,7,1,16,rfl⟩
              else
                if i < 108 then
                  ⟨0,7,2,15,rfl⟩
                else
                  if i < 109 then
                    ⟨0,7,3,14,rfl⟩
                  else
                    ⟨0,7,4,13,rfl⟩
        else
          if i < 121 then
            if i < 115 then
              if i < 112 then
                if i < 111 then
                  ⟨0,7,5,12,rfl⟩
                else
                  ⟨0,7,6,11,rfl⟩
              else
                if i < 113 then
                  ⟨0,7,7,10,rfl⟩
                else
                  if i < 114 then
                    ⟨0,7,8,9,rfl⟩
                  else
                    ⟨0,7,9,8,rfl⟩
            else
              if i < 118 then
                if i < 116 then
                  ⟨0,7,10,7,rfl⟩
                else
                  if i < 117 then
                    ⟨0,7,11,6,rfl⟩
                  else
                    ⟨0,7,12,5,rfl⟩
              else
                if i < 119 then
                  ⟨0,7,13,4,rfl⟩
                else
                  if i < 120 then
                    ⟨0,7,14,3,rfl⟩
                  else
                    ⟨0,8,2,14,rfl⟩
          else
            if i < 126 then
              if i < 123 then
                if i < 122 then
                  ⟨0,8,3,13,rfl⟩
                else
                  ⟨0,8,4,12,rfl⟩
              else
                if i < 124 then
                  ⟨0,8,5,11,rfl⟩
                else
                  if i < 125 then
                    ⟨0,8,6,10,rfl⟩
                  else
                    ⟨0,8,7,9,rfl⟩
            else
              if i < 129 then
                if i < 127 then
                  ⟨0,8,8,8,rfl⟩
                else
                  if i < 128 then
                    ⟨0,8,9,7,rfl⟩
                  else
                    ⟨0,8,10,6,rfl⟩
              else
                if i < 130 then
                  ⟨0,8,11,5,rfl⟩
                else
                  if i < 131 then
                    ⟨0,8,12,4,rfl⟩
                  else
                    ⟨0,8,13,3,rfl⟩
      else
        if i < 154 then
          if i < 143 then
            if i < 137 then
              if i < 134 then
                if i < 133 then
                  ⟨0,8,14,2,rfl⟩
                else
                  ⟨0,9,1,14,rfl⟩
              else
                if i < 135 then
                  ⟨0,9,2,13,rfl⟩
                else
                  if i < 136 then
                    ⟨0,9,3,12,rfl⟩
                  else
                    ⟨0,9,4,11,rfl⟩
            else
              if i < 140 then
                if i < 138 then
                  ⟨0,9,5,10,rfl⟩
                else
                  if i < 139 then
                    ⟨0,9,6,9,rfl⟩
                  else
                    ⟨0,9,7,8,rfl⟩
              else
                if i < 141 then
                  ⟨0,9,8,7,rfl⟩
                else
                  if i < 142 then
                    ⟨0,9,9,6,rfl⟩
                  else
                    ⟨0,9,10,5,rfl⟩
          else
            if i < 148 then
              if i < 145 then
                if i < 144 then
                  ⟨0,9,11,4,rfl⟩
                else
                  ⟨0,9,12,3,rfl⟩
              else
                if i < 146 then
                  ⟨0,10,2,12,rfl⟩
                else
                  if i < 147 then
                    ⟨0,10,3,11,rfl⟩
                  else
                    ⟨0,10,4,10,rfl⟩
            else
              if i < 151 then
                if i < 149 then
                  ⟨0,10,5,9,rfl⟩
                else
                  if i < 150 then
                    ⟨0,10,6,8,rfl⟩
                  else
                    ⟨0,10,7,7,rfl⟩
              else
                if i < 152 then
                  ⟨0,10,8,6,rfl⟩
                else
                  if i < 153 then
                    ⟨0,10,9,5,rfl⟩
                  else
                    ⟨0,10,10,4,rfl⟩
        else
          if i < 165 then
            if i < 159 then
              if i < 156 then
                if i < 155 then
                  ⟨0,10,11,3,rfl⟩
                else
                  ⟨0,10,12,2,rfl⟩
              else
                if i < 157 then
                  ⟨0,11,2,11,rfl⟩
                else
                  if i < 158 then
                    ⟨0,11,3,10,rfl⟩
                  else
                    ⟨0,11,4,9,rfl⟩
            else
              if i < 162 then
                if i < 160 then
                  ⟨0,11,5,8,rfl⟩
                else
                  if i < 161 then
                    ⟨0,11,6,7,rfl⟩
                  else
                    ⟨0,11,7,6,rfl⟩
              else
                if i < 163 then
                  ⟨0,11,8,5,rfl⟩
                else
                  if i < 164 then
                    ⟨0,11,9,4,rfl⟩
                  else
                    ⟨0,11,10,3,rfl⟩
          else
            if i < 170 then
              if i < 167 then
                if i < 166 then
                  ⟨0,11,11,2,rfl⟩
                else
                  ⟨0,12,2,10,rfl⟩
              else
                if i < 168 then
                  ⟨0,12,3,9,rfl⟩
                else
                  if i < 169 then
                    ⟨0,12,4,8,rfl⟩
                  else
                    ⟨0,12,5,7,rfl⟩
            else
              if i < 173 then
                if i < 171 then
                  ⟨0,12,6,6,rfl⟩
                else
                  if i < 172 then
                    ⟨0,12,7,5,rfl⟩
                  else
                    ⟨0,12,8,4,rfl⟩
              else
                if i < 174 then
                  ⟨0,12,9,3,rfl⟩
                else
                  if i < 175 then
                    ⟨0,13,3,8,rfl⟩
                  else
                    ⟨0,13,4,7,rfl⟩
  else
    if i < 264 then
      if i < 220 then
        if i < 198 then
          if i < 187 then
            if i < 181 then
              if i < 178 then
                if i < 177 then
                  ⟨0,13,5,6,rfl⟩
                else
                  ⟨0,13,6,5,rfl⟩
              else
                if i < 179 then
                  ⟨0,13,7,4,rfl⟩
                else
                  if i < 180 then
                    ⟨0,13,8,3,rfl⟩
                  else
                    ⟨0,14,2,8,rfl⟩
            else
              if i < 184 then
                if i < 182 then
                  ⟨0,14,3,7,rfl⟩
                else
                  if i < 183 then
                    ⟨0,14,4,6,rfl⟩
                  else
                    ⟨0,14,5,5,rfl⟩
              else
                if i < 185 then
                  ⟨0,14,6,4,rfl⟩
                else
                  if i < 186 then
                    ⟨0,14,7,3,rfl⟩
                  else
                    ⟨0,14,8,2,rfl⟩
          else
            if i < 192 then
              if i < 189 then
                if i < 188 then
                  ⟨0,15,3,6,rfl⟩
                else
                  ⟨0,15,4,5,rfl⟩
              else
                if i < 190 then
                  ⟨0,15,5,4,rfl⟩
                else
                  if i < 191 then
                    ⟨0,15,6,3,rfl⟩
                  else
                    ⟨0,16,3,5,rfl⟩
            else
              if i < 195 then
                if i < 193 then
                  ⟨0,16,4,4,rfl⟩
                else
                  if i < 194 then
                    ⟨0,16,5,3,rfl⟩
                  else
                    ⟨0,16,6,2,rfl⟩
              else
                if i < 196 then
                  ⟨0,17,3,4,rfl⟩
                else
                  if i < 197 then
                    ⟨1,3,1,19,rfl⟩
                  else
                    ⟨1,3,2,18,rfl⟩
        else
          if i < 209 then
            if i < 203 then
              if i < 200 then
                if i < 199 then
                  ⟨1,3,3,17,rfl⟩
                else
                  ⟨1,3,4,16,rfl⟩
              else
                if i < 201 then
                  ⟨1,3,5,15,rfl⟩
                else
                  if i < 202 then
                    ⟨1,3,6,14,rfl⟩
                  else
                    ⟨1,3,7,13,rfl⟩
            else
              if i < 206 then
                if i < 204 then
                  ⟨1,3,8,12,rfl⟩
                else
                  if i < 205 then
                    ⟨1,3,9,11,rfl⟩
                  else
                    ⟨1,3,10,10,rfl⟩
              else
                if i < 207 then
                  ⟨1,3,11,9,rfl⟩
                else
                  if i < 208 then
                    ⟨1,3,12,8,rfl⟩
                  else
                    ⟨1,3,13,7,rfl⟩
          else
            if i < 214 then
              if i < 211 then
                if i < 210 then
                  ⟨1,3,14,6,rfl⟩
                else
                  ⟨1,3,15,5,rfl⟩
              else
                if i < 212 then
                  ⟨1,3,16,4,rfl⟩
                else
                  if i < 213 then
                    ⟨1,4,2,17,rfl⟩
                  else
                    ⟨1,4,3,16,rfl⟩
            else
              if i < 217 then
                if i < 215 then
                  ⟨1,4,4,15,rfl⟩
                else
                  if i < 216 then
                    ⟨1,4,5,14,rfl⟩
                  else
                    ⟨1,4,6,13,rfl⟩
              else
                if i < 218 then
                  ⟨1,4,7,12,rfl⟩
                else
                  if i < 219 then
                    ⟨1,4,8,11,rfl⟩
                  else
                    ⟨1,4,9,10,rfl⟩
      else
        if i < 242 then
          if i < 231 then
            if i < 225 then
              if i < 222 then
                if i < 221 then
                  ⟨1,4,10,9,rfl⟩
                else
                  ⟨1,4,11,8,rfl⟩
              else
                if i < 223 then
                  ⟨1,4,12,7,rfl⟩
                else
                  if i < 224 then
                    ⟨1,4,13,6,rfl⟩
                  else
                    ⟨1,4,14,5,rfl⟩
            else
              if i < 228 then
                if i < 226 then
                  ⟨1,4,15,4,rfl⟩
                else
                  if i < 227 then
                    ⟨1,5,2,16,rfl⟩
                  else
                    ⟨1,5,3,15,rfl⟩
              else
                if i < 229 then
                  ⟨1,5,4,14,rfl⟩
                else
                  if i < 230 then
                    ⟨1,5,5,13,rfl⟩
                  else
                    ⟨1,5,6,12,rfl⟩
          else
            if i < 236 then
              if i < 233 then
                if i < 232 then
                  ⟨1,5,7,11,rfl⟩
                else
                  ⟨1,5,8,10,rfl⟩
              else
                if i < 234 then
                  ⟨1,5,9,9,rfl⟩
                else
                  if i < 235 then
                    ⟨1,5,10,8,rfl⟩
                  else
                    ⟨1,5,11,7,rfl⟩
            else
              if i < 239 then
                if i < 237 then
                  ⟨1,5,12,6,rfl⟩
                else
                  if i < 238 then
                    ⟨1,5,13,5,rfl⟩
                  else
                    ⟨1,5,14,4,rfl⟩
              else
                if i < 240 then
                  ⟨1,6,2,15,rfl⟩
                else
                  if i < 241 then
                    ⟨1,6,3,14,rfl⟩
                  else
                    ⟨1,6,4,13,rfl⟩
        else
          if i < 253 then
            if i < 247 then
              if i < 244 then
                if i < 243 then
                  ⟨1,6,5,12,rfl⟩
                else
                  ⟨1,6,6,11,rfl⟩
              else
                if i < 245 then
                  ⟨1,6,7,10,rfl⟩
                else
                  if i < 246 then
                    ⟨1,6,8,9,rfl⟩
                  else
                    ⟨1,6,9,8,rfl⟩
            else
              if i < 250 then
                if i < 248 then
                  ⟨1,6,10,7,rfl⟩
                else
                  if i < 249 then
                    ⟨1,6,11,6,rfl⟩
                  else
                    ⟨1,6,12,5,rfl⟩
              else
                if i < 251 then
                  ⟨1,6,13,4,rfl⟩
                else
                  if i < 252 then
                    ⟨1,7,3,13,rfl⟩
                  else
                    ⟨1,7,4,12,rfl⟩
          else
            if i < 258 then
              if i < 255 then
                if i < 254 then
                  ⟨1,7,5,11,rfl⟩
                else
                  ⟨1,7,6,10,rfl⟩
              else
                if i < 256 then
                  ⟨1,7,7,9,rfl⟩
                else
                  if i < 257 then
                    ⟨1,7,8,8,rfl⟩
                  else
                    ⟨1,7,9,7,rfl⟩
            else
              if i < 261 then
                if i < 259 then
                  ⟨1,7,10,6,rfl⟩
                else
                  if i < 260 then
                    ⟨1,7,11,5,rfl⟩
                  else
                    ⟨1,7,12,4,rfl⟩
              else
                if i < 262 then
                  ⟨1,7,13,3,rfl⟩
                else
                  if i < 263 then
                    ⟨1,8,2,13,rfl⟩
                  else
                    ⟨1,8,3,12,rfl⟩
    else
      if i < 308 then
        if i < 286 then
          if i < 275 then
            if i < 269 then
              if i < 266 then
                if i < 265 then
                  ⟨1,8,4,11,rfl⟩
                else
                  ⟨1,8,5,10,rfl⟩
              else
                if i < 267 then
                  ⟨1,8,6,9,rfl⟩
                else
                  if i < 268 then
                    ⟨1,8,7,8,rfl⟩
                  else
                    ⟨1,8,8,7,rfl⟩
            else
              if i < 272 then
                if i < 270 then
                  ⟨1,8,9,6,rfl⟩
                else
                  if i < 271 then
                    ⟨1,8,10,5,rfl⟩
                  else
                    ⟨1,8,11,4,rfl⟩
              else
                if i < 273 then
                  ⟨1,9,3,11,rfl⟩
                else
                  if i < 274 then
                    ⟨1,9,4,10,rfl⟩
                  else
                    ⟨1,9,5,9,rfl⟩
          else
            if i < 280 then
              if i < 277 then
                if i < 276 then
                  ⟨1,9,6,8,rfl⟩
                else
                  ⟨1,9,7,7,rfl⟩
              else
                if i < 278 then
                  ⟨1,9,8,6,rfl⟩
                else
                  if i < 279 then
                    ⟨1,9,9,5,rfl⟩
                  else
                    ⟨1,9,10,4,rfl⟩
            else
              if i < 283 then
                if i < 281 then
                  ⟨1,9,11,3,rfl⟩
                else
                  if i < 282 then
                    ⟨1,10,3,10,rfl⟩
                  else
                    ⟨1,10,4,9,rfl⟩
              else
                if i < 284 then
                  ⟨1,10,5,8,rfl⟩
                else
                  if i < 285 then
                    ⟨1,10,6,7,rfl⟩
                  else
                    ⟨1,10,7,6,rfl⟩
        else
          if i < 297 then
            if i < 291 then
              if i < 288 then
                if i < 287 then
                  ⟨1,10,8,5,rfl⟩
                else
                  ⟨1,10,9,4,rfl⟩
              else
                if i < 289 then
                  ⟨1,10,10,3,rfl⟩
                else
                  if i < 290 then
                    ⟨1,11,3,9,rfl⟩
                  else
                    ⟨1,11,4,8,rfl⟩
            else
              if i < 294 then
                if i < 292 then
                  ⟨1,11,5,7,rfl⟩
                else
                  if i < 293 then
                    ⟨1,11,6,6,rfl⟩
                  else
                    ⟨1,11,7,5,rfl⟩
              else
                if i < 295 then
                  ⟨1,11,8,4,rfl⟩
                else
                  if i < 296 then
                    ⟨1,12,4,7,rfl⟩
                  else
                    ⟨1,12,5,6,rfl⟩
          else
            if i < 302 then
              if i < 299 then
                if i < 298 then
                  ⟨1,12,6,5,rfl⟩
                else
                  ⟨1,12,7,4,rfl⟩
              else
                if i < 300 then
                  ⟨1,13,3,7,rfl⟩
                else
                  if i < 301 then
                    ⟨1,13,4,6,rfl⟩
                  else
                    ⟨1,13,5,5,rfl⟩
            else
              if i < 305 then
                if i < 303 then
                  ⟨1,13,6,4,rfl⟩
                else
                  if i < 304 then
                    ⟨1,13,7,3,rfl⟩
                  else
                    ⟨1,14,4,5,rfl⟩
              else
                if i < 306 then
                  ⟨2,5,3,14,rfl⟩
                else
                  if i < 307 then
                    ⟨2,5,4,13,rfl⟩
                  else
                    ⟨2,5,5,12,rfl⟩
      else
        if i < 330 then
          if i < 319 then
            if i < 313 then
              if i < 310 then
                if i < 309 then
                  ⟨2,5,6,11,rfl⟩
                else
                  ⟨2,5,7,10,rfl⟩
              else
                if i < 311 then
                  ⟨2,5,8,9,rfl⟩
                else
                  if i < 312 then
                    ⟨2,5,9,8,rfl⟩
                  else
                    ⟨2,5,10,7,rfl⟩
            else
              if i < 316 then
                if i < 314 then
                  ⟨2,5,11,6,rfl⟩
                else
                  if i < 315 then
                    ⟨2,5,12,5,rfl⟩
                  else
                    ⟨2,6,4,12,rfl⟩
              else
                if i < 317 then
                  ⟨2,6,5,11,rfl⟩
                else
                  if i < 318 then
                    ⟨2,6,6,10,rfl⟩
                  else
                    ⟨2,6,7,9,rfl⟩
          else
            if i < 324 then
              if i < 321 then
                if i < 320 then
                  ⟨2,6,8,8,rfl⟩
                else
                  ⟨2,6,9,7,rfl⟩
              else
                if i < 322 then
                  ⟨2,6,10,6,rfl⟩
                else
                  if i < 323 then
                    ⟨2,6,11,5,rfl⟩
                  else
                    ⟨2,6,12,4,rfl⟩
            else
              if i < 327 then
                if i < 325 then
                  ⟨2,7,4,11,rfl⟩
                else
                  if i < 326 then
                    ⟨2,7,5,10,rfl⟩
                  else
                    ⟨2,7,6,9,rfl⟩
              else
                if i < 328 then
                  ⟨2,7,7,8,rfl⟩
                else
                  if i < 329 then
                    ⟨2,7,8,7,rfl⟩
                  else
                    ⟨2,7,9,6,rfl⟩
        else
          if i < 341 then
            if i < 335 then
              if i < 332 then
                if i < 331 then
                  ⟨2,7,10,5,rfl⟩
                else
                  ⟨2,8,4,10,rfl⟩
              else
                if i < 333 then
                  ⟨2,8,5,9,rfl⟩
                else
                  if i < 334 then
                    ⟨2,8,6,8,rfl⟩
                  else
                    ⟨2,8,7,7,rfl⟩
            else
              if i < 338 then
                if i < 336 then
                  ⟨2,8,8,6,rfl⟩
                else
                  if i < 337 then
                    ⟨2,8,9,5,rfl⟩
                  else
                    ⟨2,8,10,4,rfl⟩
              else
                if i < 339 then
                  ⟨2,9,4,9,rfl⟩
                else
                  if i < 340 then
                    ⟨2,9,5,8,rfl⟩
                  else
                    ⟨2,9,6,7,rfl⟩
          else
            if i < 346 then
              if i < 343 then
                if i < 342 then
                  ⟨2,9,7,6,rfl⟩
                else
                  ⟨2,9,8,5,rfl⟩
              else
                if i < 344 then
                  ⟨2,9,9,4,rfl⟩
                else
                  if i < 345 then
                    ⟨2,10,4,8,rfl⟩
                  else
                    ⟨2,10,5,7,rfl⟩
            else
              if i < 349 then
                if i < 347 then
                  ⟨2,10,6,6,rfl⟩
                else
                  if i < 348 then
                    ⟨2,10,7,5,rfl⟩
                  else
                    ⟨2,11,5,6,rfl⟩
              else
                if i < 350 then
                  ⟨2,11,6,5,rfl⟩
                else
                  if i < 351 then
                    ⟨3,7,6,8,rfl⟩
                  else
                    ⟨3,7,7,7,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 18 then
    if a < 15 then
      if a < 13 then
        0x0
      else
        if a < 14 then
          if b < 6 then
            if b < 3 then
              if b < 1 then
                if c < 11 then
                  0x0
                else
                  0xcaa8dc3ee85a4cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if b < 2 then
                  if c < 5 then
                    if c < 2 then
                      if c < 1 then
                        0x0
                      else
                        0x3aac7d0a5899c04594afba541fe42d5673547cb7b921c3bcf64bc0f7ba2453d10eec05d0e6cd2d6942daa09a20bb6ece8714e9f2bc146f71a2acea1753c692407eeca881b34bebcc5ef17262187104c8fee490f0b7e3b88c1d0ea8e7b3f54cda9fa3322b79d02f4913a0706561444b94d79a2c22c1b7639ab15f18acd4e713edd800524a0bed4ce590b70184d9454032e975cb0d3ace44285308550b621a05d33b116c8e9a26e7349f4b63a8db29a62727704651c582d2a4ae7ba1c021554675257ade666aedf3c956a100db177bbceb445f006e1a491a8016a88a77312c68c1eaaf19503b325db69aedde093a0596a06c72634cd64addeaaa0e052c4876d75684488fe18606317
                    else
                      if c < 3 then
                        0xdfaa5fb76f155a2208ac1e402e392e4f6e979f7985dceb2fb35c06b091a66418275c1dacd17442744b5d3da1c32865d0012543bf82f405edad73c505c00a3cf1359b3b4c595d20945d655b135195d0bab6592ddd6a42acdc0412e77ed6a1d1c850aa2ac59b55e661564f81a2c1709e07bb121179502a1b6fcaf1d9b0a4ab10d1bbbdb1f6f36681551b128c5e05be04c27dfcc7988003dc7754b1c5d3489dc5143ca6e59c71ed27879d20f82c21ecd30c0f7b6191d612e6e6b5aa4dfd26bc80c208e50f4767ef16c070984507470db526a6d5605cdac5bdfc684907938d8fef06dde63b004925fae49176d84aaf2b610552f8c9453e6db589da7681d002600175b00045bbc60d3868
                      else
                        if c < 4 then
                          0x31e68a9627d6028b9ca6946d9c125786e94f6067534b14324e65ea81f884ca97131f3431dac89b9b16551027f4517afc429967b8b50579cc26e2378324839086a4e91939a1927d5cd2b8731c74ee0f88044166a9286d3c419f07a6b4655d6b2ad97ee65f1a9245dbf64011646bcb484c7198ea0b77b153eb951490126cfbe72273e4b1d0301a1ad12c6cb4e4a82e7b664266f468725b6037f0bb9c57ef63519039c9cd6aa9b8e82312fb9d9d688d5a910822f53c2b24b42b237294a02fe8f28f1b369105611275c25b08c552b925f7bf5b35903526eb2600b495a57719a55b45a70f07d584010775e9d3ceaf18267dee70830060a10dbb1a94ad086cf03629b2f06d477dd3393bfb
                        else
                          0x1410853a556cb5bee892816d888caa7117f3d8e10af1a6212d3194322a26f1ff24b637ed0177463d7837b9465731819850536f617ba08d70a4ea5ddbba86f0ca60a157b9eab81e461683c0ec1c8f4b8df9763d92e852b1a8b406a110637405732a89f87488a27339c38731161f92257ac84696a9753f8681e0891d849e9202cc3c2648f59a060a5b49191ea39e2bc5c6b4678d503c60586d7622cf1225c8ab8e6b026074ac9339ac203cae38c2373769b072f0950817c6577355ac9a4ba6de394845cbc11da026d16e31d92eef663b56e79202235ae67de1d6c21b8ace36032ee067419bdfb4c0bb343a7427dea5c0e0ecc629997e98d416e1595154d57d81c89e63d48be259a4b5
                  else
                    if c < 8 then
                      if c < 6 then
                        0xbecf093ad7bacd6b2b540dc1d3c3687b2dac8b5b28ddcf0c56b6f380fb447f9ef6cd9e8f0187c7b26da9722a76bd16b281c7f5b5a340338db2bf86f6a3b0415262744d9b51f334d4b957d91ea705c82b38122b6926347c11884b8bb3396d175324b3a20d2b816757e25637ef6d2283a9fb72c6da235c0d73d971d3379770586b80796b719b09b50ea7d00e2655a11a32ddc859645cd18c8da9523d274ead785f3bdbb0b566e4e4830ea9c4a9fe02b6eeb389cd2e864272c39baf7919d1a29718c828c43e019cb6acd29251260c3b1970dd853ad5e0ccb9771bb21a9cc70487abf802a6502b7adf29307c8836a780b097be2b8c76af1ee206cd66f0c3d99d4cb2b59c763ba00c6a54
                      else
                        if c < 7 then
                          0x8029e8730c49c17e09b59eb4ab4001674779a4b5cd6cadb3604ab7ca19e59493a2340a5a55c8487d4c6605fc4e2ade926ae95f706dfae29346204220225ca53a89c169ee02d97503be7475b8186e2f9126da93674dc0a5b1f82a0601e8be353389d208de4c77d1048258eb9c1b47f8058787bae94181b3afe9a6244794479c4d912c828f409bc30e767ca48e44baab5c16c6568426bc2e9dd695032c7af9d1026d9f0db61e0cf6167cd68c81fab1e465f53ad4ac5cb36d6ed2bb28301716b8e80cf88f5313a65703a1878976a030b5bcbd6ce65afb3bce07cc6e977e86798270f488d58c03668e49e2154e02020c9bfbc8661cadf60badda362297068fb3b016325260ee0ac4c1b8
                        else
                          0x3a5630d735347de0904d6e5bc1ba733b33bb2358d824d5353645b91c1cb41b6c51b41422c726e30083732ad209a1dd87ef786f79fb965e55d9c2f19769a3824deeb5bab9a1581d57c36d128e9aceccb9c43fc60ce4b3b5e024144ce2ec1a38f90c96fb5614eed419d115d4501a6d25d4f77598276ea8eef9aa0192ad05135993ebcb666d1745e7510eded599ba4d1bfc14cd978f040255ca562fb8688a8b87b0f59ba657853d60260a248052914480ee7a1f09c725c9e495b7d758939e3b9824e5888e05328195ad52b28e5fe963433d9360a79700e4c44e1f7b00007b7864e996c08e163ba109c423c864fcec91b9e55ad10e2af04c8dc7730f6edfdf5aa8c881640751faa4aac2
                    else
                      if c < 9 then
                        0xc1b871059e5caaad80434cca694af86a29113ced828289332b114fc41b0de6a7841c814c6713dd74a62a4b129b0720f587b8b4036e49c704750464d1afb17b3c43ab4deba103bca13d7d027a74d40b0a2e79eadb6b7e173f1eb0793cd770db3bdf206f9d46682324b729d23c2579b8ec37cbec572329f41db63ae85720710e0e6a6d9d7282065eca4a2612cd1b746561c247e154d0925df891a10398e1abf07ed4cc68f571e0e9f280ee6cd5731071b37971b6e1b0a8c8db6f2abd08f0e2fd3a5aeed5c1dcdac556044a36d6c75dc02fa9f65e391f840da3c54205e2beed09925b7b63174595cf7bba695f29390d8668428b8c5ce8a9dbcb0e451ce8cd843909f18fd26a83e8fe5d
                      else
                        if c < 10 then
                          0xc984ccbce10875086393542ab27900dd90f50b4ee54913b5227ddfd06bedf11a05edb8cbdeb4f4c42c62eabcf36d7db067722019e7d6c793fa5b0cc0885b533cedc4987b1fdc03f2e1eecba77d3bbaf251bc646ae8e677a370cff09d350e41ae4fc73793680044c9f38cae406f7386df3419af5e970f66cb0812c234f44514f6370f304779085c0fca105879f68facdfbd1c1fb70c3b8d86ad7573ee5853677f595a22907a57a62784e83b577ae1834372b46912337cdc553d01b8e786e6e26c60d1a3a4875f5c71b6970c8cbb34f3392188f0a28a506143d5d2061bb0def21b10e98d088139777807a96cfc84b467a49269283c7d5d76ac2f58a589e92468a37ef25eee5e9cb87b
                        else
                          0x5d4289741b150c479b02f10e01857818f00fd910a3890a86e3356647c004bb21c013a62c983bd5b42cf84280d09aeec64747bbd8c8313cc03304e8996978cf4b204491cdd2ca3d1f6edefca222e84f02ed0a74650307e2159061a0f72938720f8467a7e6eb17006113b34a12c8f962464ee9ac03f697452c85b02b8558542669d521deb3bdda50c69905c3b1f051c45bc28c050d8eaec8e0292f704a0e015a1c15f9485e51b7b7989b3760c3b5aaadd4811f4b8fea7e4e3c6c7a68765fd98a13aaf40c5af8fa21498838bbe031538fb1bd923b9d08603ca7d162d9375c8671f3151201800bc480513e8c352b5d2ade3c16e165d2e5b2edd827a9575649ff140fa72603c7d306ba56
                else
                  if c < 5 then
                    if c < 2 then
                      if c < 1 then
                        0xf0ac947f5e4ed2e694d4879e588b2770219fb01da04c270c61b987233368d01465c644485e7b147c35af857c02687a97c5c2d5104818acdb862485afa31a195777b715f748b84c6e9d16963b8ca87d10daebcb7b95735ba7a90dd345d4f1ebdd0014d92d2ca01b591176c008ae41667d2831da9ecc3c9827f393fad4b5ec03b347b2a072406602926b36ab357b51aa5d8e3955dd31fc50a4f79427208df15742d3152cd60bbc7613b153564b170f44ad95aada0ecd340276b8c2710683c4611d440da6257f07c59937c2ed083f117b4028ca0ac829bd4cfb41065bf194107400f1649e8a40b9a63147f420a3dc815004f2a35b8173c96df3e36450574987b051d0e1ace573103be4
                      else
                        0x7ee8db98f1eb2f976260c3d176879f19078cb08585ee6739a242509013646304cd7bc8629f42e73e458e51d8f045eb6cdcf3a022ed00c2396bab61df4b5b52530d63887d12c181ce31435ad05cc52e8c2762e149a304718c210ab2bb668070b675ea785384e7a73d64d99cdc8d49623a5c42d6f0e8697197d9e2e289d799a5c02fbd3ea6aad12277c66ae23b160250106fb01c7f994c652a99c32d69ec6def5f83d6c3b2c0a50b3b1fc3968f81c3807a844af98ce14027ee0d976a26084f20d9803035d9e9f796a4e99d338ae6483715b32360b812214a6ba069e7e0b2a462b5a602e23574b86e9f19cc5835c51fb51a4ad5db80e021c909083db2ae188ee1d214775594f5922077
                    else
                      if c < 3 then
                        0x73cd3b164a39c0cb1401d045673d77687952e3bf2f97961b651ea96ce58de22cc6b59d53452310ee7e5512f768d068a386db8810e2c53b78470f579574d6eabb88cad9e803c8aac612e57a7a54c91aa95bd5b18eb58cd3a8af30c2e6eae46c3973299b676b8a7e58bb8c01b3b513abdb0213ede6a24e14db2e30de98c209b6fe5f1bbb80b571f6ea21e3cd79dd0b0a2699b4fa0fae13b7b1bb1a60b3250ab98f1cfa8d760f273d616a3eced473eb16fd4e2eeae477460e05d30b86a2fa51838236eac0c1b981a9b4c828f322b4a2e00492db881e29bce746cbcc11d699286ad20ca0ec8abad9a885906b696b86291534cb8864e5c5c6a3a61da52785ece241dc7229a0ca7198c206
                      else
                        if c < 4 then
                          0x1a5d85532df9e1289fe93a1364492172ad088d94a217bacd41aba108f336d875ad487773a07b50455d68dcc443d5d5d6978175228454cdf2a826a79dbc37533a4e78e0c4475c9645ec097ccf21a577a85c18343a46465d79eed5b87d5d12946192e1602680712b4dfad1f1a636c976891d2e8267288e60f84969b6f025649085df95728f2adea9424c3aa4a0888bbde8d93ed96f61ee9571925548a46478059ea4ce243d2daf2e4776c408cb41c4304dfaa36ebb8f42aac150e5c1bbf1b93ae1ac2eca18fc39a531a3a6ca742b78eaee2bb78c162fcbacde39863a3ec949e09882575640edd367c20048df4e301869b1657c0334579bd94cab4d43d72a0a102401cb12a78721f9cf
                        else
                          0xfb2253c16b74411f7214fcd71663662c69cb9bf012796fbf90eaa2566ecdfc82938c4e4d9b22213a233abcaa0489809d66258270429e5083e3257947172a24a018475d195e4b8e504bf4eb9a816f566947c1013a9074d5d966021efa7712914b2d0071decf7de00e355d348b1869e7b34999a099d362d653cebbeb52da2f496a19b712b30be8dd9300b911e73273cb775b039a6cc80f542e67cbbcc5aef88e87fb3c54ab2d637a3d9a0c697e95a989a5c53eb4a29879c7c04909342cc7b338aab35d03c77851eb767b32d6b7246faaa136246992d2c403bc8142a4aac36cd1566de96f6b071dd9823678745174a9a7a551f936ecac6f58518713ad87a32a68f3c08598bcc14360
                  else
                    if c < 7 then
                      if c < 6 then
                        0x8d070c431df6d016480018f6170963ae273cbe6815ea10bc357040aa85c71057b1af1b3576d023633699d2a1903b2141e33446679a84f222241f780d657b66984e0684b7acc11d7795840aa55c43a923787901612d3699bfb9d3a8879f092ba45ba680c6be583da55b35a6607c60ad6c57f5029018ba73181f20d228f0d03666d445fa98d82219a24f23e46399b9770ba37d8c4b080b22bc512263a8d19e90933ba449fe17535e37380c51bd22facd935840b0020f6137267eda46662e6de9a069db719dcee553533b929349ba2e49ebc7eea1d8aeb2d5f7493277ad2299e8290d7bc8aa99f8d208e14aa584260c25068dcf36c4e0ec11972620c3b7e87d588062dabea5e94a2842
                      else
                        0xe5438a31eb847438a89d219ea6ed629c7bb3b286a7b23049bf82a208a5d0c7a9bc0e6974d072f330c26bb0f6b190de0404cc0ae461d1a5ccd97048e801f5750cdeb4cf35f71cd55c9303cd8a20cb99e1c26ca58d6f203c9bb3f5d34c08957886b360d8894b4a26c4455c01e0589e55a74431adac9bb19c800a39fb9eed68067e36b7a5e1a707f5e9e8b298db8c60c79a5edc6739bcf7ddfa82bae2f165a631bc7b27c661c046898014a47304ace2b39bc00999173482890a99691e89f3758f383e1d49c2184ea8171ee502a134e3c678d00b29b7a202fa093360f9cf682d4ddeab6c0deb8983e1cce8956650ea940401800223800c881039dde7b4b76fc56533933998131b93b564
                    else
                      if c < 8 then
                        0xa367e8cd33547a039de406579b41da018df62cb98df0688cd6509b8fb39894065805010d96f29f95a136b48145540a85b9eab43cc8b5bc19185d6bc69ef7f05bb6602ec29d9d23083badf5d322af20bc4934101a7c97290a6786506a87173ca24f389906a1690040970578ada957e7a9b6fbd4d6316616d51359845096987e63a05b0d71202e10b9a63bf35db57c2914690b735c5f2168a8682539f617b24b6e18a357848b833c6a85d220e96d0998045dd04bc223458e654f35cf0c447e8f06679add902a5e5163de79c987d255eb98f3574fb9ebb89507a54189373bdaaf6e11979caac5172c49a515be525e21bd5e18cd61e01d1cee135931804b95254c0f92f78a5ccb5bc0f6
                      else
                        if c < 9 then
                          0xd987ddf256437d18e38a849e4b7b5f824172ea5bf92d3b2f963f3705103cbc0cc7352e22a0a0d8ca87fb753dab7d9364d04641963279ab0b223001daa870453e25a7c680a4e75ce329570f713ea4c1badaef4019a76acf995a5a12ea762155e8185a2a78d1f688936fb2a9f30c4efa303398c0ad612549ec2ae35d143ef7a053e41154e250d491cb09de810bd15346da432db98332c6190e93bab117d0a9d953cc0148ab61a51655d96208c0c9e0858592098d81c0f1e1a7c186195e587654f328f95a93c9abb53448d79e4d2e554e422cb0da5dd56427f69b7854cddac02c87a16595220539a30cc05204829ef082e817261921d7e54a85da1a3a1878cc44044b343433f3ea1a17
                        else
                          0x1927670df26293c3ed118e7282d881837d3a3826a83ae058045729a727adc81780116a2d4c84732c5b897d4d302dcbf37b836479d9d1a5030c3a06d3d1201c989daa34c20d5aba11b5ed8b2e507b51da16ed1beed64b3c408925b7c5f3a9d0a05169c811fda76863ea99cabb837d897114818e8972454c2c4b605a872de949b7d1b2216c44ef24611413490e49a03c284aee9d9894f56e19b77934e0aac6920827500a76dcbe7aa75696bb6186ae2e79afc4ee46600821e960c0e04d2851e0b2174bb48dab7887cbe70f75c01b4d53146818e168d379bb7614bc27b8fca26d281726326e63c017e93cab821ba0317432b2debc826b37ccdc8b7bba9e7191f31618689e4c4b01a3ea
            else
              if b < 4 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x1aa5a302b61bb352c52f42f961566ea9d9d49150f04b2387131dd22051dd9db3f1a3050f3d53646e37f2563a57ed080ed0f47161392bc834a9d0db4766bbf24ef4701f6de0ef8b588ac2eda1ba2c5c4f28d9e13aeecef21dbdb553b0969e12c5e8e349bfc1069d5011a2875fea93fccf846f48c0d58d3a376b17d5ee8530a787caa8ac4cc48ca373575c92a8ecaf8266250b77a03a9e1a7a2a472c92975618bac297522d10322279a92011d94aee3b79e638a9ee8659ba3dfd0534a802294c233266f73d14b0e1b6ee2fb6e0ad937162b3ac50c65a3d1ec45e0365ab388757b7f269206f8163f612bed9ceae43b73d152c39a921bdb2d26e0ea881220272d47f90050b9b67d604f3
                    else
                      0x29e7b7ba9eaca7745fcc7539f2624c0f6c8335b73395de9e2d4ae4970cee9685a450b0d56ca05539bf04f17e6e58704b735ab1c9c59e902c5726fcb14e71cb26133425a87bccd5815608c2aeb84f701a244126d6e7a1bc641651a1834404e17a0880c5abc500d37cee088da16c5388857f2028feec503d838cc2e65539240dcc5ceef7752155e403b1479c9420833a674f7be4ee771d790da26e91aa060d0d205adc2debaf5cb60fedfa1d484a23a9143cb85c35681563282efb377bc4de59e7e586e326fd373873587c560dca4a4cd3c60d49ba8942fa648e2d288b28640f0c37bf259feb6353060146a00a577aa2f170603198d688cdddb8b027923e8994a91de788587217845e
                  else
                    if c < 3 then
                      0x1da2559355671c4c9c8fd14498e017342821dd038c300d46124155b4c734eb0c56826a5a6a19a1426794873fc720786293b6ba1c9d21e6cd5a41f10efc4ac72bbcba8025b90ea037d28f49ec254a85b38e5a76b3a03792eca161cf35b9a4b711754ebbb8353aefcfb57b19e16e92413412c7d8a7bd7786a4c7cf899000ece8a488283acf2e68dcedae0c6a7c9c299c615b66f6a6bb98dc58eb3724f2431cca91bb8096eeecf0b48a20cc1dc3623ce047b5c2b24a5b11b78b5fc7f30b1f3bb3b10ba4b97cc79a976d789c9a093c36422a6cd46d31639cb025bb3b3b7b65589a0b81f8ae23993d0ba1845cc4d4f3628a4ec8014d37889b9ac05d6e9d0b66f258ca584b78990bc5ee7
                    else
                      0x4d57d216dd4a15a21ab03afa55c261dcc7e4b8656bab3c7a82b311081e8dd4533753160d1ab79a9223d529ae053d8b75f03efa5ac0d75a48efc366c43ab7fbe996781aef3c14cb53636a196f81ed6bca1fbef3e9846a9656a25a7a5db65387167ed08fc96a72257eb7c456e360779fa74b60760a070f66d09ef477c20a3132dd960cfaeced71a536ee24f19cdc5080d1607a8670d508ee35722bae8c88176c1588f3bc9c030177d280dba3994095b6ba675167a258743b9ece4a0d2037ab8be5757974bea8c9303debe298b740fec9e38ac55d908a1b6db407617a6e2724605e9a0bc80f4d83c0da21de328ecec956b070b9b10426f9d326d515ba3cc702e024f8ef6e412c5dff37
                else
                  if c < 6 then
                    if c < 5 then
                      0x9e34570b4c8c21dc13be94e562b870d5c1862710088ce95a152b197ccd2e51f2478ed73698eca1cdb7dda071cb389dfb6e45a7af9b04ef4d0d4a6b9a5ba1196e3a0b75e8284a29c6aa5caf37c64d97bc27ecd665243da7b661997a2550cdef067c6a88c1d8d3208e46689028897b28a24b4b8711dc1696e4d183e9065e27a6be10548caeb3059a3a549fac81efb5ad01201488193805837ec1edbdc6cd2d796e6bcb30101be1c0ac5297e720836705f9e036c1304cfc33c632a449e52c02fca8b6771b46c202376f0510abb2696929c38668691984afc69110c2a7947212e0dbc98f23a1b9232bd9116473983b860a516af7750935549642086f3de7bd712a88d969c2c37bd9af1c
                    else
                      0x174d579a011a2b54dac2d28e6261c621ce8571061f9acb9e2ce66cf0f2f4e01996d5fbec811db522a0f280f8434969c53343e5122173be1c4d6823060549672ed6e2756afaa0f630e567c2ea41c0280dec9950c22a778c5669b75250c13b0e180b4d54e32a8a8967f9c6a2f29d559e29ba294ef4ad18fb4dc282e8ac2e5edf63b4e02221f278255c9469dd96d27b576dac4b909db01676de4b77474de7b6c3d6e3a33d378f7b2ce4d740767eb753f1f26e6e94ce85d70c19155fa841ea96b984b2e2ca2da0af9c4d4e84882491b374d6b34d1969c276465719ea1c0461306f7f0aeb6508bc32867943c266b08e5002324031531826ad70b1d156502b2b8369bc56986c74c704bd00
                  else
                    if c < 7 then
                      0x8b08b0dc82a09a2a43a4826d210133190e065b982b57b1035d6b84036466e151424741804d2adc08c7ead655144dbb2dd3096bd0d76c4de674020d1879e052112a9328a04feb7ec13369a3ba17bc272d830caea583cd5245af1f02e80779d51abdc0043d93c40556c9af51fb4268860f88e74b57a91230c52b70f9793c3c05f5957f2b7a970ef1c1d1a2b0c7341a7d71f0bc55b8695fdb9986326208b59c109eab2009fc10f33ec4cde1a41ac871a9c4a3628a8e070b3251f95155632e76aa9c98c1999a90c87eb9dc4d6b06cc2bc43076e17d400344d15faeeb40824126be9bb601d9b0de2b37bc1990357bb441e6a0df627ae638e8adcb107e6b079dd765c4f49c935012cea2dd
                    else
                      if c < 8 then
                        0x49016c6f3b6b92bac917405f9c608fed4b5915a51921a5142511cc3312bb41c963dc9d77965a4a99e983c94807536c5560304e7491765f00a8a24dd9b045ea0ecb0c7b4e8e0a0608b8bde839f92c1527ab876b43ee1889eb6ec7c6589a61d7b0d13327e810766074b0e85ca75d90f782f3d18764a7bc85b864655aab80f6a913958e0c163e4b16b52d86946f0fa821687f3c0d0906bad0a9992633d29ad321d312923e075720762211d65abe5d42e9141724a626459544595310510d4d0bcd3a4b685098dd655df16e6644f07d87422d872f1c2336a9992c58de220af9412427236168788373db2ee3f48669bcd7352f46b5041a61bc440b1459a2e39872b6ecd8108ceaf8a0a9a8
                      else
                        0xc2ea27b04b9f2154626361cdc589437042d2be2e2039ed9bed7de142f636596a9c62b07209ff0e9da4ea7ef4b34628142e185d34b84f1165af4ad4f57957a0f1d5c09511b85062544c787719c49b6c2b6e2f254b63a66109465c12c81562ec20c255ce522ef3126429476424f12cd84e00199a36dca56a1bc4246500f4e96a19f453cb5f2f9ee8b4f2fa81c2551b78e24fc80044326ed58b85879dc319620064b7b3ea63db48c60291a10924eec1bcf81a2c14f37b31b80c6e1780884f57bd040ec993347b5469f49dd32ec0d853022b8e8bc09a44d815196d1a2e59d8ebe08d0005a6d24fb807ed30eb92317c2aeb758328d8d209cc96cf09eda7b24897f67dad7cb001d6517168
              else
                if b < 5 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0xd187869f9dc92ea775dc3e8480f245c9a21294f843b4d5a6b87ea7a2886ab954815f4177be19a6227185c753121a78ec16c7ab36d75e6c7a7b42a02cb1dead3982586b35649210945092c8d5c3dbbc209aa6edc92aa89b95ba539005f45494352c11942065d0a8cbfcaf171791208d36a76830c871ef974aeb9bb886ae47397744727891690b60e014441f73f72cf02116b0ce722821298e2195e36e091837869bd3c7944564b51a29f547e890f696da6065fa1548110c264aeb90d1176952219b08896ae1854680544800472e21b6a0430b795198092742d1a5a438f9c73afaeaeb2880203b716054b06b92183e2d4d86ec3bd2288d2999595f4b4721878164ef1d8d844e5b3b3c
                      else
                        0xdd84dd6d2aa08bc3a503a9e914de75538967290652b3b2f6d792aa0ad33403a1a076a9a1d0d6851d389f0010e4625c458519717ce6b25c5582cf1ae0dbbbf3d531a9b1dd490b8dc5a1880a1a58dd54a99da60cfb579f2b46827a0846576084de0a3ac60b12c7e2945d8caa306052d3664da6c5d785beca5bd9735fbfcd56529189930339d294f759960be355545eca102717cff350f0e38c60a60a80cdfe4679a63b2107927127a3c05072e058192a93064454c35c7b5f021252b27d72ef7baedaa4f160e0333196de9e1929bc93bce52a603418365b74da336a9698380e33c6c92233d3b1774597ce0c13950bdc81d6cd256a418a1d582583a962ae06264e5f3e802dee1125aa4e
                    else
                      if c < 3 then
                        0x1b7a3b368b697cf657e9903a09a42087c09ccf2d2490434bb76119157720f2d3df69386fee26f2d4d12d70e66fbeaccebcebaa47340cc6408e264307d930a9a6b6154c8b81d587a5ef553094e7d7310b063517933a7233e2bb926fa40a6aba9ee1008c5666eb9c51a18d50f54715abe313a035d0354f44dd3c9575bfae4689e3b818803c6d00abb5640f01fdf05ee05857033b6e789ed039fa0ca09cca19ced24e23c95d324f6dc5595954ea4ce063baeb57735741224384a240e0a984860348d81791cf8159adeb1b019d8945a4c3943640aba51a6a55bb531878af723cb22a0f4a43b5853739c6f6f590d32e56944780e31a8bcbad4af4c1581d315532c0cee84679b812efb811
                      else
                        0x636aa2bd339c4e5e6ee2335027a64bd9a115e98ce1d7c236a141396c30567e56a9f1b0d262c6f582ddb6ddb329991334f01f23eaa7a70b4d8b88617990d5ba43384f921b8dd1e2b788df0c81165e56a5ab571da8c074455deec02c0bfc7646fc7d9cc5c8f09bb6e95174e1182c1be288f4c723129ed1e0573112aa938a2c11a177e52821c47ecec86438750aa805474e93024c8baf0f5bc3f4a768fce00478d81a57b857f1910ea31e59e97814eb4a7c78a71c2872e9429d1129760e392bcf0ce6a0980527585c20af5b200389b9e80e936b20c1916772d9f266691293c4034393e656a26b8dc49cbaa1f07101a6a45dbe86dd5b1d16b4ca0274e723dc1979271a84a51312df7346
                  else
                    if c < 6 then
                      if c < 5 then
                        0xd399a4582f281426926180ba5cd900bd54276d0110699452dfb228313ef198447ba48eaa6a6a8a621b16c1342c4e576034518a7da8cf8af069caebec0aca88556b2480635b35b029479bc0d2cd8569a3e5df50a82dddaba90edf54202f0d9a763a8c386ab6989e59e475a79b1230d0466b14a759210b304fcd60cb52434c0a17e11a0b64105e6d0c4b582ddb102d4eb183650b7239e964f7ed2306ad6f372f5867edd77cee0a77ab816c8615173bdad671151d790db7f6d455e70a1b2d08c7f5615959084e31259240bc5d811ba328cc679c0a9b91dca8a27d445c12710c25b9e9d20565ea3b480481e9d7bacd8443528f07056867454629924883851597088d0273f17717f28850
                      else
                        0xe0c38ec89283a11bbb2316232d05d0953ca4841a363301f0de7deb41199eeb7adbea9ee9a510583d26502c79d93d2dcf5191cabd73fbad38ce1d90cedb5af5cb6eb6445b430b354894a783ebb2e21e06886970478d2d494b7a42b15afbe58c2101d1bc9502e7f041aac22384c86f0235a42c02a1a28a3a1c7e4d0eee2bc29a8ad77241931c4260311d78a0d21f25fb464dde81c7c74fd2b87c06996e08124c85548a68d6048d855034da6ee19a5978207b1cd86db9e894e187088c805f65ce5221b6ebdf6bbbc7309fd5bcad9132c88d5b293e0e972a0674c448d8b46a49eec008a5148de39add61dda6a881eb0f72af787381a578fb4d46d9755290225c09c273adad613352a9ed
                    else
                      if c < 7 then
                        0x3b8d2e5b255201e8dfcf48dfe0fec9320af5ef48f021e90e4e609762d296465c8fe6fc86c78cfc200024632c9cc839d9f0e957cb021d8929219479da6a5b7a36c45654a625ac71574ccd34b49dac285b3bd535e49aeee7ad1244ceda01c317d2eac1ecab7d00d56f3254c57a9624e71fa8a264ad35375c1cceb06bc9d89bb2392b00cae919cb208016374dc88f0758329e926e16ebc30d1ab61fc431dea4d92ccd7195dd046810588b044f59c2947d99aa6d3b41b5129998f358349a12bcb2ad383ac8ea22a0d045ac08e712bfbbeddcc24192f30f59697150b014d330790dc4eb08b812ba4905d30358819d36ade68a0f4a3b526ad1d4e9c316811b2c7e09c02b74350b53157ea7
                      else
                        0xa9a5e6e7bb739481b8d0a28e249c607d97d79d8c3bb04d878fb130d921d5e187d8da29494000e56b764c7437f00205981b1e13d29a091bb647eb76bcd555ed7a9a730b1772a13adbdfc12142e71d3455eda597837a804190fa854fb2ec927959c7494bb2a8ebb5a4ab698c0142febbc2845bdf7cb12f6516a190278689d192434dd9526db107382ea7f1dc930a80d10399e412e064190549c89f6468aa936966b49d2a50a1187c97566d4c5d6aa1e0650250fc84a54ecfcaeafa763de94faa43ac905f3ea803cd2d4ecc367af103f32b928ea9fe4087a6c8ee77e3a353d659523172f1ca7c8c7615d39e36c9ba461a6e710405624b002bbe130fc7589f34d26c25aec0a812cd901a
                else
                  if c < 3 then
                    if c < 1 then
                      0xeae4a94055b2baf88882eb9268e291e2ae1a3afe0ceb26a2194ed1341a77e1a60f06547cad2b9e1961e32e29a0bb926e0c38ddc8c1ae06c26ded69af4e811aba8db8a5c6faa57cbca19a1cac7b940b853b4fc73adc3886d6485c8d96e08ed4c0191a483b6f35791e20aa79daf2d98f25c368ce9e44327daf140662c13aba89765908deee428eb0e7be289cf2266b89ed6b9d75995ed3a9134a835b5caab3f27a9335ba987c45ac84554d7b3fc28d90de48c7cf134fc8eca97d4c195bef28b7f6c7a8c4322a803cf7883225ac1544e8a9d21f9d22e095770f22e763d84d330417ec980e1c68331d5c314775f98feb539a905063ee20877a75928b446b39c536500506b2827a589c18
                    else
                      if c < 2 then
                        0xb6b54a16ac41cc2dcb09488f1b52274d1a5c74cb39ec6cf3d9aafa1b49b1dde734c3b5527cad03346273499f14231a598243b3a372149ae76c23a22f80196adfa5c8408a903a95b79570db6f62a7503240766d45dd6b22d40104842bdf2ac7b1cf809ac895e14640e64e72c0bc31370f1328a71e2f9f33f291d60fb6192f01e691eee66052eebc869aa88e10d203229b8991c844c692136ddb84b1d4cc90573a8ebcc1a8d0dec5126f019cbc028c6a77660b4c870d126dcfa3e8726b423ade6b2f49fc97a5294cd9915922d2d7ac0a1d0f193466d6dab7a524b98a6577311c212ec906f0a0ad84c84b3a5b75bc46f8f80d93e6a93937238160a84b303baea8a624c08802b1b14600
                      else
                        0xd5a9b23259764067db3c6b38d20c769485f4355c00c1255bbfa294101eed8a263b110dd3bc62ed473611e4a0af2d87979a9c5c2f994bb2feca4f82fc6580f9257c5312e6ddd809d8e5ff3cd57bd1ea3f13aede441c5bb0d6ce4e67ca1f3e4a23b9162e6a96f77e651f7a660907713a0dc800a93365469977b123701a2aa872484ac2634ff1535eb381af52da83dfc85a05eb8061a665c4f0a8da842fdca69351751dd59a1ca576b8ca0e767de855bd5bf56c4aa25ed9a379f62216c4a2e55d19e026f0f0aa63214ef00e2f351f04966d0d6934e15301b1007c85d35fb70dd9de3042e58facaaa552e4f9e0cb2abcb4821f7532894eca299b92bc12b71a94ad2adbccc75eb456a2d8
                  else
                    if c < 5 then
                      if c < 4 then
                        0x8c694ec6b3a431fa8bcce06ca81803f098b02221854cc2021fabf196cc236dd3cfe6a25b2a5db21c844e3f63d549c2e13c3f11c75dafe4b42a408084622e179f86ed49cbc6c9470ccf1b012a61acaa0bea3f9edc59ca8cf3088c6681a1ca335910bd910355d28943013f46582199424ef1926b0c0ece558c9600a304987ade7bc8934c345ca0551541f499bd08db45d9b92ec10e2ed54b5c35783b6e2220ee382a2780d9d3e5a93194425c2937527e4cf025dc08c5c3a440daed991db81656aa4695a68da76373b60a2cfb3a9028c60e21cd11355e133a0aa282f5827c9fcde98ed73084eccd90a612c0eedcc93ce50469d1f60006117104016e4701ed57e715fa99a7a90f1a0970
                      else
                        0xd313372470808df291aed0070a4a0ba2b2707debaa2e15ddd150e963655690746a49b4001174046e127788cca69097f7648e13424e9519c121661175d3c2412fcf1f9df16be5522044c88a298b0b0710d8d8dbaa4e4d224dfb8c74f881b91eba1dab60337f0f9871cf1aa56116bd89a78d0d7c324c7e82df76cd1047b3596c5267a9edf99157266d38d86dab6d1116e9e160006f8ec81dd9ebddeaac72870dc43db40cdbfc3cfe74ee11c9bc57c0040bcfee16b2982d6e17a544c2dd88d7a1abd70e1504d74c1b55db2e36b77bc3ec8cace74c49b22768ab3b2a8404260407c6e4b49284602d177fc6c701111341eebb80d977aeb6890859d7ef674d79dd551936d3cc628748904c
                    else
                      if c < 6 then
                        0x634410338d623d31f786ae4916b7a704496d0d2ac7791e63aca705b5060320632468e59a0286ca61076b20a87131ea5f4e8259dbb7ce069463da401e924c6c855a194025cff2dd868ae143bb54f1ca0e929ba4f25704683957e9ddf8dc9a296274591a3e9394d8604bc4e01fcb88728d94120c11d13012c86dc6564339d925c7dcaa978c4e510d9c975d8d75c59e5460bf69e2a0c8ee2974db7df4288077aa08100b1d5474984d0335712708fcb37f0ce28e381df322f64939052d581542a095b288dfe1fced0d005b5a11c15159418eb2248e8e23396d396f906df19d67cc3e3b0b02308353929eee3a405901dc40186d6e2c3732a0dd07e6360ea80d72ade5b19dea99694e9f1c
                      else
                        0x1cf8634a00da297267520cd8d80dd5b42aa8b9bef939c8aa513e760c5a9eab1943d6371e3e7762daeec4bf456aad138a5e40caca0b9f59058464d066f0a1aecb7443941b475faa59ed3ee8733ec13949a4030705a9398e4817753c13dd8f877781b36db36048ade4a0b951d8858d168e3b6eadf767d44937ada6dce236149b522ec9d9229bb32e6631684422b2784d8c32db1f76c7072b9240ad7edc0af9e9cbb2b1a9a8804ac7c3266aad0d854ba6bb9565cb69db2662490bf595512bd911e51008f062603bb7ba4a555ce4bfc0cda3821bbc9a4b3a405f90d5a19df99bb417ac3665b48530b2bda159a2080fd0b9093c3e057f9b7b0c63ac35c1959a4ed8ae00125eabdeb6d01c
          else
            if b < 9 then
              if b < 7 then
                if c < 3 then
                  if c < 1 then
                    0xe7bd4ac52999e9a628b31138b1e9547a11e0165cf20ab7d9e607fcf15d07cc30731d7dc50e018c0c2b8b6ee90378fe633e2c769059726888a614f4252acea9a917ea28febad0eb92684c8ce636443bba58b3a2aa96f23a062d38012e333b15db0067b39e754638c7680124414ea21eb4ee35dc48c70e80b9d6a3df229490b584a691d22e25c22a5574f5ec23f3befc0fcb0e058c3c1a31b5764a3b7563b3b63e2c81c6c33c610b1047b4e53a571a84d531413b75317be63268f001a139dd13846a0b29c4a7d294ae54b1b9fb5fb64aa88ce8cb874bce69c31f1976ea82036cd784a53d99bf3df3b9fd80a94d01848bda1af72c4b3373758bb6ed45d052e00e31f3189eb9100360c0
                  else
                    if c < 2 then
                      0x8abe680586590e27e86c081a258336c505998e1cae0111808f1cf447623b2c95267d4a46eccac2363c8820f744ea1126dc7f2c41726db1c3f55255f1058c98623c13eda7e6708947b1ce3b88cf2606f8f0ee3718bf6d1037ad7741b9b7adb3d62a182ae5d14e1ca3f3065215b5425b54c2b506c961887cc095ce87cbc65aeb75aee5d3912df235761b1e19d71eb572e343524b506029a5edbb00cb4841922e4c7208997e4e7c28081505ae38a34842abe09e00c3dc7b0c840ed494c01d5562a34ec6db49da4f6571a40028b439aefca90ecce817a4791554997a6381c65c5007fac3b17991c0350cfedc6c443c429ddfee0d8e8ee64bcf82b5538a2ee996fba05d72217af47d16c4
                    else
                      0x819cc83dbe23dc63947e67a8b680baef04efc6ab26bc130ee951c21a8f399eac593371bbd4c23b2ac8f0c72c6571a64ba977d9eb1bdc049963188900f2c584d696332c50538df205d153ec7d307561a561d7054195126dae568b11279c65dcf82ccd87dfaac59dcb11834abbe781b3484bf28d765e69518f3044e10edd3740de11e42a3266dc7bba948c95ca101ee7b17c038fcd8619ed3972073463aeaa36710244a1e81dafa09580b500ba98787909d762454a5d8147c28d1eb0e49c7e9d84d2ddf573ce7a184d718c9c03a4c8e1542c0e7734b656e0c2dac0b2b08da7353b016dad1fd88679197e3b1c7c7b5f6dad4ca6a55ec569e7c9030a1436bf814ddc4a566f322f48fde6
                else
                  if c < 4 then
                    0xcd15a33462f716e9e504039bbf67f2c9aab6aaba90356954f3aee2b83450d4017875bbf0cd9ae54e7ef39c52770781a5db36cdcd26c882d9c4a638b39331f0d5daf2b613a66cf0e05829d99f7cc8d9542e52e082f00632dec1c65c1381db9207a0a6a52b8ca62085a7dd363a5e28c000135f51eecd1e36dde7aedb75dcee32d8b488dd923b80329a5d88668d6ad8502ba3346c4f68f371779d12d1eb0e46abe77555a203ecb863e8396c602269dc81bcf54d0e075939700a1162f0bc6116e2584690acb7450f3106ad9b6e1a992f1d0391333d43a8c5f258d217548ede1c7ee2aa9358f4cc166cea2403cc052a63b090b0151b9ed87789ac436b3b232f169b1bac47d132b348bcb1
                  else
                    if c < 5 then
                      0xd9c497e91a20eb175d36fe866f31ac5d4a894fa234789c5e31fcd4ca0507a8f39c623a9be7ad9deeacb390910e4f69e17d58871a7ec70db0d835881559366261b1916ba609650076b12e48ed567405ca68510500d8c4613da7fcb132d38cff03a551ce18ebe429f6a49015da76a2eb8b04d0e38ba11f99e2cd947b208d43f062ba530f2fe8c7dddcb9614727b44ea6796a7ae74ef5e7dd42f6c3359da49c8b890a8533ae9a114273706cb5cca6a5b32ec73a6e0114a794e546df0c28b6479e13066e13ac50ce301c41b59a63b78dc6e5a2569573785aebc766c5d82571376c5cf5987ad59c09d6973eac4fae9820a14955be076777088846b021f71bddb64d49bca53fb944925282
                    else
                      0x4921391f39a8ce61a4e9b60ebb50a695763b066745d4576ade6057a83ca639bbe39f0174a05cb8b076362fc90fb0ede33a314f187cc72f6316a39ce1e60d9d77ce297b7582db37419fb963417372e8fc4d9e9af959309742d63015f93298f23ce1c418610c32d2ceb11c40f24781a59655f5d30c89af88aa03a6e379a18c3480de5d6c3546606cad891586a179c26a438eb9512152816f264d548c578ba09d64d931951f3a0e9c2b7825e864ce5ac1dd8c8e52c924fdfac40817c8a4d73e7a1e67a223650997eaf153c75e61c813a60b48c9c0421215e527bcdcd565472a450e05b2b3202a7af81abbaf8a22ecd6761b8c9153344d6ade5e81ab354e2af9f519e576df4c71832241
              else
                if b < 8 then
                  if c < 2 then
                    if c < 1 then
                      0x2d1b02b910f0ef9a111512356bb823d65a58a6f6e3c4f33790ef07a3bcca30356ea3bf2dc481648b64138ce0cd7b7244761ee6d8f5ec824c4fa579cf766d31819b00b9f94f3af3d1afa9f8f10165b0a7a2c54c1c38095a0e18c6eb47a770436901017c50ec75ed94ce1095058092537a12df2f67464913fa4941fa0ed375d813f833709bca8847507cd9e18a7894b64ba650cadec287a17dae9b790be696c1f0044ac774b9dc5cec12fa30e021b5613619eced935dd0ce700b88138ca47661578b0b7c1507cf38e29d8238f162698dd2cc7b8ded92d016645cee8a8f8c36d390e8be7c5dc486d61c3adce3bc91e6f498bb6534d9609dbc7cab9dadc19baaed6fb29398cef4c81760
                    else
                      0xadecf2673dc718338a8449879c4efc23992470aa52aec026f089632da3cfee97976498a572c20376bcf53e09f64008ac51d90ba9e317ad9610b6ae9f1fcb14adc72816aaa2236cdadd49f5aebdd554f0d8a809358eb206bac196563a6b2003ebc43c5bc3af32578f1c5d1cf15fbc1d190ec5ac04e3ed4a72e6ad6519619b9775c32d4215b4d7cb708df488a0bb2fa04b0da7c5521e1e75219fdcb41ff0c492c14ddb43c9a1ae4778cda0343abe46319933d763e1a2426c146439709d243f6b423b9869bd07692de6ea0ae7c6eca33116b5a03d9820673d6916ad374e8771eae89b281c7082bbc72b108bd449189aa0947cc9c0b8c571995cbabef626b891b55139a8dc4e5a09dc69
                  else
                    if c < 3 then
                      0x7d69d769905182750553698b02b4129c6ec6cad3412ed5473e34df6e40e74e348aa628992ddc9432461e5e1a9aefa2c8a20c315ab7e0141a1c3c0722c26911e982d6d97921da96014d1c1fb6f18ccf8d4fb2fd915af6b4839619c6681dbb130c555f314607c017161149b5ed90e3cbd44cd7c6e6698b81168e18cbc5296e077420b4ef15821ebb54091702f9809b55b316528beca684f2eca16f2dc56fb9977c379c04fd9bcc5852c74d5f18d9396b0c178848132b5804098a9c8e54f2c5b4940ba2b3e34d78be671ba630bcd5c6f3e1565f6fb35f431d2f6453eac26059ba9728ea4e548def06d266266b49cb1890155e5d92659763c06ccb7e465e93ad9584eed747371cc534a6
                    else
                      if c < 4 then
                        0xb38861d92091860347e35d6845e2097e2a07aa9263df9bc8f2d37aed5d79ed3e33044d1bd133285c94c712cbb56897a024f98a428ce612ec4e74b584e90579d177884994dade52b8235085a16292ece7a6ec0a55d3830522826aae39063d737ba9ab66a1e7f7b6b3196f0dcfe0194e71a1fa488319f32c321d3f207030d5b757b537516a6042c7c32a09a8974e733195e6dd878efdc14644dbd02f1a1016e34a66312dc9557525abb30507155eece56b689f487bb6b63c818b40a21d78aacaec9012cbc140ec7e8bcd7dd2f8224763e117879a97c71dbc376fb6cd502a3b060d50e7385911faf4b0246be9aca137140d54a6a6652d3257725e811531db334c90e0c17af18052654a
                      else
                        0x380a492f51a181139df0bd0e03a78b92c6b1662aadd06c365e6aebb6d27cc57b913de822cb8de48f84e270bd28eb0b5792bb60dbb2718472445008242b7df5165bb5416ea1d37b47850c2655f296a58c8dc45d90f342e3b04f02cd9d59de057401551b8e294a747d58873e2a37c16cad991ecbbb3a1e59a4170c2f5f997768a31ba23406f20d670a547b8c51532084d454495b7688346c93bb562d409232c52a7af98adb72cc3ee5408ce9cb3f2e7ab28d5ae4c29c5d7abc728d02535b6e384bde8de3268ebc31596dee5489ac1142a5f7103063d4cc5e209c0eca435b0391021f7a6c921f1a788038804e94c64f111dc95e27f2913cb346b762fbd1938740aa99e0c5beabcc06c3
                else
                  if c < 2 then
                    if c < 1 then
                      0x86ef122a57928d5072a96f2d0abb53ba8628dfac90b5b199566c4105c91e213a3ae552dcb7361a74b174317dcdccb62dc49b963f4081504c1524b1daec0d957e0cad22eecbd2d9a539812e1a71e4086ad0ebc14aaacb8bbf201e991f3a0931d05b82bc5d3695de395f407a44a52630136f213cd9786a08f11067819c0135ac1ddd6264dc645927a234335262f4c1a7eea62aa3cb9cdcb0f0c52819bb1ac4c1c5624d18f1cba2d1248d0d6b21c5ac32635ae7182b7babdaf06939614009aa8d54ab02e047662e05a00fb0b8c985b54e226aacc112ca1951c867cddc2a39dc44705d5ba0dc6e1942eb7405b6e379630c349765504218a3459afc7c9edddf9182b0bc90e4664cecf208
                    else
                      0xc5f7785e9ae51f8dd66e2290469f043cce241d02954d7545235a417fc6df8f72f598fbd64d2eae38125a544b9cb0e5cfa8e4508fb5dac09c5e3130f6301a585b54a9208e2bb483f42a80f7ee384ca70d0a78c4503473346a54c12004db901783cb916ff37a9c0da99e7d071fdb394886ac0b5817ede8051a6f8060966e6b9825732022e96b758e675487eba0ecd1f067d374d9622d35e9c184c110c7077e4e7c0e078981b36c052af026f77d25b109191bbbc48a9d48b7ceab8b624d45cee24cded5f764904a5b9141c98b82a794b24dc21949b505b64101c51a1ef2a179b1b241222a41a6b4abe9704838d664e56af650bd39b72d9d30e9657140533fa185a1e0baad256ab42057
                  else
                    if c < 3 then
                      0xd33e82f22f38df7c6b6394ed13a227ead25b7c37e165296239bbc5ca759364558edd438ad131a10e02679da25284e7036551eb112dca4635e159d0c5df3eb46fac41411dae553482a5971de739d0db6de6d10c16b7532ad07a40dc26c73f4b61c1b7d754ea9ba43076a5bf33875c386df0fbee1a4e0676ce7f09142b0d8e2d18533716b1cc111f055c7a4f53eb8f0ee67f2d79944bc0ca8bc06a4d568e64f099e0f82e2bd9c4635e0e976ec4de4984b1aac3c393605e5225e600b5ce17b924ba9b3bac37aa61652bd3330a2c7f6f09c9060dc496e9ebc9fc4f1ea29839ca8875b5ca38f695875b1f16f70c490050db84421a0d84628c7219eac47935b50c5fd0912806cb57497669
                    else
                      0x267cc832491d1b8e3a7acde3d8b3b94026a62404746d02a2793319de0d76d6a9e19405ce2f9dafa1bdbb8f80e2be17867c8298e3254c19f31384d2c6ca596c7e092870265f097baa34741b688a7c46b98f62e3c2ec139321f4fc06bcdc87a1e06f72cc51e2ba3653e48d4514e0536256116dad7b9e26f2b2162cecc0283ad0061d0f48a29c9229f2e7ad423f3b7acf170d8c5a6d11bc5970018d245a781705001e4030c1ed17b116ae5ee4cd713082ccfb0430712f8ac5a0461a20f15b6b46674628af40b426df25cbf30badba92a65f7c48cdb835a4d677b25bc9446ab28acd4789d3a027212676f2908b22a9875d47e2791b793161429c616a5c27c0903b72f982c262802b62f4
            else
              if b < 10 then
                if c < 1 then
                  0x23903aac4858c1235d37b48d0b12c0a1fa842c62d8e4b858a0d4aa70ebcd219b60d75e287ef43a8682cd157459cda1115fb9905772a278c9629d9f3c3495674e7288f0785b4716c1d8a3fbe4bd55556ac48992efeeb0a9651954965822e670e3544ae06e2d102b5b2d6cdb826dfc02a85b0c0d234a9dc585af2c9bdfa2e0a1bd2da002304abc1019b7c72b800117c42944d4cec1b9669cdb96298dc3cf9064aebc71e510432b15d1a4ad54ce838d1b8019542bcb98bb005615c116253841b88e1b32693b7ae041ff0ecbae76c6d29cb0094fea919087794559a6a669cac428a52e8e6dd10d4c685e4dd5084bfb0a301b5509ee21e43acf60911547643e9874937455c244bbb14906
                else
                  if c < 2 then
                    0x42d85f43ce9aaea92e82c088dd1eb2190f2bb39a13cf71806157b4a1704883954e1efeaa5688a4276665c2f8c180db5cbbc59e2b0b5ff036553df2924438d60b09eac49d15a89e3049467481c2dbe9780e5f8c47cd15866e61e64a582527086d7f1f1d76574d0d45dccea41abd4912cecf385fcf2886a35f7555b4290f00117c8394c20c89ee61ae4b2bbad7a98513776ae11c8b766899f6501b4e47d80b0dd8ed8020501f49b98a8f745253441f3552403ce2e0ec4c2faf258b1709ec474e66a51ec8d51d18c379f59aa5f62a68f4c6d46dade9d9b0085d4e063b554d9d3ef1dcaf831a8ed915d2ba8a5e28a94f60926f8d5a82ca1422e343b612e101089c16372a42b743d48e09
                  else
                    0x22ab6b626411084d807d35a6c1eb635af4179ce5d97b5a25af426f319bb984ab3a4533def26306c29891f2a5129e6c4e8acbdc93b032a58513680d04a3a5e2f2d4f2357a8c897cae131cc015e199ecf7c53379c9617511b8050c3e5827bb7a316ca8147b6d11caa5805fb0c402ac410d12eb8afee550becab8d54e8e2540e1d01ebc591ea88d1b3f5e4a1b7854aa6345bf7b41b7a2bb855af1b866e9b52eefd5f604e16e20e7ad133dad41c9152f9d9418c83d571d4b8db64a643b1b560dc005bc1aa405a213e173f62eb8658687e72adb44754dd3db792be29e07a2a36ab092e3b5feba558f351af728a266470060a539a9145f35168f495c746385b9dee33a54c669f006e95655
              else
                if b < 11 then
                  if c < 1 then
                    0x22b6fa0eba1c961e792db55501458f0d41e02b365ca4d19f204ec3cea105844ac2134eeb3dd01b72f4a26c3a2460c80395920f99382ede5dcbe12af8a1d7b6f0d93423c7000a8534eb2bd7d5db309ca451a5f2af1e3e13c07c8b6f669fa4cd06ea4552f2343569718f5a771fb41d9c1085b5b51c256e19f782080fd970b630202f89c878ef0ee9953936c276469193ad34941deaec2b981113843ced9d370a6d8f25b6b14828841df2f574362e6a25b066c5fed73e8a158f79dd6147df350cb54d2c16d1c2ed10f7ae172a2a7277ee7eb34aa0062b27944e1aeee3490755a5bc7361b5b5edcba9ef56355de1d15c515179a9f853ccdaef196095564dbd095e5b8a600384ca7db39b
                  else
                    0x78a2188719acdb16d55cd36870bba467ae0358de70f3b602ea04204e91f3d4fd52b1dd4a5348ef033cd715107689e497189f3b1b69261261c25b0652a7a7e1bf678c51fa6043928c2b6b0268f0415633ae5cf30562354b7db20585715a7d79cf6f48a204ad9061f1ee96f81450b4f6d02e17505e0322fb620086b05ab3197ab778b73b811d49436f4094ee14dd476017b17881cbb0d9e6197390b9dc2da1fb58501fcba7497918b6c1ddf4dac3d988eaa247300f9187848b262755313ae2f6254ea7331e30e3c58a48296d7056a5fb75c89b163d4dde4299aa3dfa2683a5c9ae97ef649f635ca007b5f0c69e8dbd39b982ab957060c2e2b0cc0710a04ba425ca22d6496bf9a959d2
                else
                  0x2252543a3ab9c64ba5da9b5b93c244b8e08ac78da13a684c53c520de93a94982daae71876a0f1fc58ee2a47ddc19b6e6503122c297cd54b004629224a26e05f03f2ec6e1b0b87e45106b1f7e14e8136a6e7f401b1fb60c349e2fc2e5652e808b9041516b85c661f7dd0e7569325dc5bedbbc0861f41018098f6361aefb9926ec21d23172af17785d59a4775ca5ee614306f39015a1569dcd2cab6dfca16814270d053d0f352b2788a1cea3ec90d74dfd11d4bb583c3d57504bc92a689dd8f7abc1fbfa246b4854f3d701b2d7330c7b95de18de3d522a15bcce591ad6b46d86ea4bb1aa75b9f0e33f7b4a917a48671d89719d0f370470a35ae89f420680b849da6709997f3a2dd5f8
        else
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xddec5f77af187929d2911ad2bcf19b7da2794afda3ac14446d49268f2028417d2129edc5a3389ad5a86f48cc057a5cf15190389e2e877b384a2959d40d2cb76a99143465ddb3aa432dfb85df2b7c4fc7ad16e252c92967cbc633519b8e46bd23d72a0706ac99200aa83dd14eb52c50bec51ec61f1a90fc762811ee5184777603b550e284985c1c488625706083a0b7d78c676587794cced8cf843acb4b006d61c8df968a96bc4ab47c0ebaeb284e4f28d584e1de8e1d0f682f3000e658816e9fa3394c9424c260721f1ec11406c26cbd8bdec714068a1eb61d4206a5911fed0cc9e12471ccbb6a558ed028493203cd44a099d50dde705aed1338f87a398812b858e83ec4650287b5
                    else
                      0x4867fa82e0b39195b99b12a975f4b731d599421e28ef155a7032b30ad6fb65dedf6f60981f5b437342f00ab0ee0428370f5b41f304f279679fb0e0433ce221db128f82aa2382fc1fb6330587735158f7f606a11f2a064d81ed1700e0171550f1a88ae57f500444dc2f4f8c47dfbeb82f3764812c6dbed0ac4c700486a6eb4e7f376c46f083a809a62d1ee311312c0dfb246d55a543b6d1b7d9d047a8715546e2bd648919770a4c716c0ab225012f747ba22d57b39764abdd74b62a2a11e1dd1f00a2ef3691daaf24bb3888f24c9a547af29f76790d3a70d7cf2ec622da4ea13540aa9238dc611997c28ecea8bc532bea84eef1548d0d2846d1c57c1e8d81db3a9a026c73c554e612
                  else
                    if c < 3 then
                      0xc922864867f957c7f96a12907730eb6ca2275e80874579929b94a5875dc69486542638e227486b9eeaa8083e7c65c110ee64e5590ae34904821751f535ed1fb9fd38c37b997524e2dbc6260a42dbb2f528d02300a59d6538dd9c6b7e2f5ca5fab62c35a7972cb372f8a30c40b39e8102f5d51ed1da4fad40530254d47017d81f2f2f38ce3f77780e9c4e2938410907fac0d50782eac721835f5792cd55d1c1eb26c2bdab226242eea20f34bfc15420861fe17ae46b7c60a3237c8d2611665d228a85ad335865bd9ad2488130c8e96a0fc6f90212b7a8bb970c9b0d0820df6ba1530699d3e9a4f5543086947a46e5fc699c6c1b9a5c48d0c3f852e3dd1a463a9a2b6b156b1356f94a
                    else
                      if c < 4 then
                        0x45c4f5c3c6258895773de6784a3d4aafcabc85e487192ea8a6506e2085fc45a165aa1752ed2c5b9671b2db7355ac7e618da6d1953ed0b1ebe52c3eb8320a85c3440a61ad32af2859c57de816bce4a6fccbd1fb81b001e5be6112d6c312a94a0be6993b8611b79cecd16690f7bb1057caaefb32774392504dae4e9143398a092b781da3efad7e9934a574deeb3805251198ea389e27d1957d621facad2ec0c5b815c2d18b7a706b286a2d320ba85fb37592ec5374a5ca2c20e21fa675d35c5cecc8f5ab8f693545b5f75d7e3a7c7e8b1f2611303c8e4610fa344a988f9e5081665dd8639655e54c5ea41d5981b24b530dcb1a07de40a685b54f362b4345b59135884063251fda8732
                      else
                        0xe6ea365362061b12cbde73a03699f689f1a505568ea468d5dde5e36a5e0f556031eddb522cddc66e9d0961ad8749b9582c1883e7ce6698684ce678ed66a929a91b4515fd612d42b9c705dd2a28582b63c11c40bc9e7b35760394df6b5084244fdd32ce52eaa1023754ee0390b7034825e1bbb9f5d849ce504cbc9b634e9a4249d6db5356e0d8b81a64a5d86636d0484acda8c9e1710e7d2e77a46bac76bec9886497088d1050bb3b32c69f833923b90c76de0b6b7dc0ce419156ac08b03e8117317980f1da52bb5f2a98a090eacc52d6a19f9a36d61b66429ee4b9593564d2cce218aad6237d148bbd464fac832afb9608474dae9e638c51d2121473ce3dea28259014f736032895
                else
                  if c < 8 then
                    if c < 6 then
                      0x358557d271b1ee125ebea6df6e45ac05eaa268c2fa4ec6d887ab95330a8532e37c40f68c35c9ca3ddca246dc2ed20903de825bc1870048b34f4960ca6cb218d4bf27e5beab7d204c7e330e07364b486e8240ed404a6bef0114767f9a619b61240069070c38c43b0497952b771d57a6277a89c6004e432aa497c296e595d4779d3060e2b096d75d0029701ad8ebd9f7014b3d41cb7c19463e075ba180d055872f90de43965428583993668b0385778e3896270aab2ab6667c7e4e658af59ad240b72c2fd2bae1c51e3cb7889c8a9a19a18bd6df99ba4f575b1d1c581e948ce6bba88a78a48931495f47d4bb3c91833740c2722941126353cda0a1bec41700e987b575b4c4146fbb41
                    else
                      if c < 7 then
                        0xa4db1c1b4ddcad34299e5208cc4a468176edf0f381e6d41791361c04e16d2e25250b138b6f6df49868cc4904aa5d8b4f2c6af1a339641635012843cdc1f0bb88e926c6266d62f35c356b410cb0a0a51d0a8e1af4370eb44d58a2da555962c9e5bc72828a0244e14bf36c38579dcd209ef7ba69bb03969828a4dcc1b3ba434255ccde8acc7dc2c04509215774e741f030557c2d5e904553a597ea402de373c5ef1d496dfc06d589f031e4529715a296232a977b20e01b68c928772fb0449ef19cec626b82cd037b01f2d2318f5f0e084e0540d2131855c0b7c2cd1fb2dee53e6d58669b49e7a6bb78a892c98a97aaf83a2d828b533c74d2ab530a1b7898b6009452ba122ab21fb062
                      else
                        0xbf19bb2af4b020268d0e390177228ef0bd2754f4f7676adb66ce27360199a85c10c5b86e9c57031977af5810d37bbf043de2e702c2c3e8a3bc1e301cb17c79e02e23356adf2747e91da20720b6237618405eb3709e41e91fbb47686ab642e6129af4e903329a0ba03ac62862e5f2cde5f332a5c367974aad84ca3ba4739794b6166654f51603dd06dee40f648052d7b3bfa70430b36f09f79705fc8347904ff3a7455d47df4f16851de0720f0f32c43db92574cbbd83e298a4fa4df41dd966331a514c5209c82383a099d60c0283d74120b5c83d9a3c350620c1f1715befd10a5a78604bdcfc6c29d27aa4529780b46b5b31aad832e432cee1da9980cf32ed845c43867a89e15349
                  else
                    if c < 9 then
                      0x8ae9dfc6b5e6a693ef6eaa9487395823885441482bd0aee868de8f26069adb6a59f16089c2ce4fd94b14158c0068b08f40e7b27dd29c2f5944b8cab12e73a6117d9ac080308984aef1120c493647971b8ab849240d7a1129a754050a4e02d64ba6c341e81c40ad40304eaac5c0cca5e409de90549189276b9394b31051a644e76eb4ee9d86ce8a376b719815062a30354d381d4d632a3623663a63e3b2c8bccf43d62302f2184d865639f601e65d567baf5741369dba05810ca13bb4d0c352393ae24cdd2e4388b1ea5192eb80c49e4965c032b5ce8d630cc16d7b1d33f58b0646d211b73887a21406997a59a103041b63046e7408c37fac95a23c009fa82e179595bce4dad87948
                    else
                      if c < 10 then
                        0xd432b2a28a62e7361a46ac9a5aa620add43a5b52f4314ba7d244731d8ec41dfa2a143a40b01653c98d65c727af44c6c7264c9167136f2099d41011f02636f7340d42461b250132dec4c94d556956020aa338520fc8642b599a6cdda893438bb6acae56202e48cda89dbd22c3af434169f3b9d21e4431654376b1590860a0e35668821c495658387393632b734a05d5cbc80563765e3bddcdb3750185029cb3451d1d610b5721feb53e68edc90a69433a9d221ea78ab01909ecab283ed89ae1a4cb3945355836eef0263baac70db48f9351a96832b48071f5849aa8118b97cc6c3b86136db7ca2cb2805aed1f332149df54e8db48f320190a0c51263b6de389029b5c286034ace293
                      else
                        0xeecaf23ad0536d5f349ca083d2ca600ec0cdc7a52eccfce0c067a844b74e88321b8f1446dc4dc951b49b353f08cf68514b256c3219eded70d595291e9e87c43c03d9ad6907e34657c6b8970f82906296c5c741c7a9401d5503fc6f092a7cebb16a24aa4ca5721b87590b0a71bd6cc53b9184888c82463258301f14e1b2b0da36f30f1bf4e0d6415961214b7373767124b2c6a7b8283701b24669e16a3a870b2edc3335913c088433ec3abc86cc3a6af6c0390894270b1a18e756ebba91a21a2aacfa3429b6d464ccd7123ae006b5627dcad215fa8cdf35185ed3b6dbacd582030c8c132142dd2adc85d5cef80822210639b64f4d4bc009f3aa30b1bcecf048aa91b759f1d21853f7
              else
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xd1e2919f225eb8994d6a10e3313bcfb87492a0db90819047103977b35226b0b64cba4544c34c253f052d62a84a3e7f1bd55eb7488eb4133a0f88d68659eee82cc90396b6d8eb6e81bb6d4b9e221c574a27d58e54e955ada405047f2f1641f11260f3e0a1dcd52f0be09f950804719db65b37ae21988bc2552aaecac935ed052d58ca61564c52b5933a3b4a3e77c2ab8d3ab485361000bdc6cef3bb61ddb63c4609e0f390764eb3797a6cba4b2af1a3ce2150db4c5f230dce428853436b1761e67abea4e2d52f175e1eebb4d06ad00e044d00acd453274ade2eea93275261e08a28aa7413b0a8c7ba7ab5df6772a65c76de131abd84d9018a43380ed3c08b0ab6b0a1c61cc76584c4
                    else
                      0x3bc2d87152a1e0cba91f15311efdaddf59cb5e29ea058a02a52827d2a6a3d383c6d0692786a2db0524a87332514b84cb89a492dd6f1dbb7cd27eb8ccab6f0770bb85e616c09cb3c771fc5a47876ec4c1b57f8c3559d12def71a7268f10b7addb03629cd9117594f49ce00c19bcd8109a2900eefcbcb9773a7967065c194116793c3f313b7e22cf492d362279234c8de14a255442c5db9bb8b52086d96dc272b8658a535249cd0933e331874784d539dcb7ec228a874e69ca0a21ad5424472a3436e9945a6205ef6b6a1dc8e0b26a39f3baec147ba04fcb15e8b3c5908428a6d86f6b311b42bc4d09b8ef59fb282271d26e9043aec8c7332c473e4a56502126742eafe5542e0238f6
                  else
                    if c < 3 then
                      0xb6c3b19842610a5edd66f05accd998a1751cefa4dfd37c05615aade6d1bb7a586ab4998cbf8cdb374e6f029100bce7ed05de48262e46ed0d254177b3e295705f35b98e3d9fc4397be13219a841ee087bcb2f9c760343b6ca71c1a536b18e29a02ee0d821c6ef4d88f9cdd8c8bd08a9e6f68de4191fb06cd6be82b5f3a88d5adcbb1872c183ab8b68565d026c779275b6acc177e499772dd25cd60103a0dd8f6de3b05d1c296b636742db905e4d715a911c325d0877728e6509e7dcd5c144f22bc07e180d5b9f864d0b08d206bcca7c41339f23ac32ae28b86db4848dc779113551e8f12245e34a54925f7a97fb9e6a7461429fa6716d8806042e45db45bc9b910aac35d8c070e1d2
                    else
                      if c < 4 then
                        0x6cd540bd807ca0f005012993bc2dce18481d9164f3915ab4d3c22c90d7f51a387a83b4e29c28a645fdf534e90981b54cc4a956d6a34f8721cca0a9f8ccd6018650829071e07b06a6f33de042c708ef8d49ed9c27397cc9d0e571ca4d193a3bb991a75c5ab9b216566c754bc73b69a18339bcce51b95735b76c89fa12c51a8569480ee3dcaf4d079a8ca526fee69fc558d84c960767ba2ba98fc655d4033631edf7fad4a27cc9f06c4d270dc4c7fa19a00a5887f8248c6e01656b857a37ba00163bcd0bb362caca6aabb28e6af22068a083cbba4d5489a8dde3c300317a9c728d62888d701a24b2818bc9819d3c5858027683daeddcd54592b46c8bdbf31177ebc3e9d2289ad59cb1
                      else
                        0x1060f783c54831817bbc6988011358b570c5cd40ec83983981a034462279d4de8ea6296ba4dd64c85f233367fa5f3383496c12a7b25d26ab53b51569121b6a4a408740d77bd9d4e9653c2994762de6aea86c40dd2cca1b130db4dc8b0e3d1a80285ea3107cb4c923788eab656da14a8ae73c79e972ee7c93ab90b93c46150fc90b1d341d29c97008ae2413903378c2b68382e6b433935da9f859faf0d8b90e36bd712661f0a125b3afacf768beb1b5f8cac20d62811b0abede74b957b460dd7350cdaca743d03e01874065e2e5621d29a1b70e1e06b1600c8dfd9a135cdaad186af1b6ddcc66840e62820858ce505a22477eb5a2000d8af4728b1809d552008cc5423ea71b5e20df
                else
                  if c < 7 then
                    if c < 6 then
                      0xe05c69f2af65e223cf37aa00472b31a09f52b2e2516115dc871b728f5dba4de0e9b61c2bcd744d0fe508decf31bc85017a73b94b8cd29343a9df98748c22254c842317726d59d9bbd8a35685697ae7e176ba044ae168da4aa924c8d4b32b02b35d95a0f52f141a5d17f5ad2444852e323748f753cb4526e3ca668e4c83468345f40b757bbb8b185d49906960fe56b62ab56f9223e496b1d5b5554a2ebbd01afb9ca0d4f34683a811575bc1e2cf7e84e5c34acf62d8cb1d5a40f3eccd0e1f1b04218548aa8c8cc4ed97b4b399ea16ce8a58aa30e9bad13c1639bd092270d24dd685a7b1c2c79db517de0b4c2b18e511a67815d6e656cba6196c65190cd594470ee844666955ab1b0
                    else
                      0xc40b858f4e0b4f8c9b002defa25d106057dc561242f3a2960d7e976fcd6f468e92ba42056008763083dd5433714c74ba8c8320886219939aa1ae2bd9c32878959410512f36b03ad6b50754c804ea03b2290e144766fbf601a8350556925d46cf952cddc7abd4d4734a2bb1d8565b44286588c6414f9b985ee0119722019fcc2a41307d24bfada9a0032786a805ba7c4f75e5f20bb6baae6c4ac160c7af237c59e2e39ef4c98fa6c3d1d515ef49f5c8325bc27e693a8aa44a34e96f49e064c80cb37a2e0df69a312f1cdc97888ac016ab379f0c5e96c36763ad1f2ab25c70756e7478333b8398f360bed930c356b58a2066eca98629905da899c0961a582946d38c2b6e5118748b98
                  else
                    if c < 8 then
                      0x909e5d9655e58f2b97ed77c88537b89bd0f608e753a5d436ede294048267c9af0c0decee0d18c68094a1404b41b126864d414e962d0c90bfb8e9b0f2cfa83577188d52d5ac153f1aca567e1eca91f14a48554816a7be4a192602571a13bba77270c89ae0543650e346f05bc2c0eefbd6a9784c68a8a01d0ca4303a56446710d904d651d4ed129e9632f1d8c4a5ed8cc5ecef947c936c6022d236747040dead4e0399a23799f9e3409ea0f54daaead7ef2860f1a567165133904017dc5878802a0ac5e46de394c4f1d5ef31160a45155a1346c5ca1bb8bf401545e66cb35a6ea908a336652da6ca84e512a57384e37803b9824b29d3b1933ef28f6f0989973894c9e4a30259b66e2
                    else
                      if c < 9 then
                        0x1d19f93721611e4109df6627490c50c132bc6a6106cd5a0f4d40051ec17a243024560d215db327586571e095e170c5150eec504e6b7909fac0d79aac7957b593cac77d372f8343a065559236cba65e5750483843680729b083eb933c4ee792f92b6ce16559f801446416d1682df68962eae38d063c3968a963ab4c2fb29f1820aba777e82484d544d2611a5a827b2be2da0a04d966b45f6e5986a848b9578a6d44c5d77a94872e29384cc6f082179dca6f49cd8d2e5b441bbea094874fefca9fcf461059b163de2728e32bef8df3c36d2d3a4177f346c007c114440d135bc8ead90511231a7c22c008058541d7cc8ac6dbc5564cb3a691e62614f2da79601381535c0779cb238dc3
                      else
                        0x9373ab6210752b671372b1399a5174042cb680ae7916aeb91c2d1d3b2b8c3526e70e6c2da29ae2ebcb6162914a266da38cb7a7231569108963d151b31bb682814a80d775873579f44d2cb40b68b87e54a52c1eeb5e5b283324555b348970c9684e74c13a90ebcdcb944e455ce685eccb0e3023c6c90da1622171950fbddaa161e373a89770af2d9cae259b24ecd430418270d0aede95e1beb3635b93e8332f8a90ec1d7093054ef20f519ae8fd0f4500b622e08f37c6f11bc069d2a727083dbaa192d117b9d46a396b900a5c25451da652d3e657e75ac7b505323adbb9c97b174c9120d2b11143c4c04c205bab389bfc03a40391f5cd9a8eb644c05172517122a758a3aef4bea9fa
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xecc40bd57c979a07306cceb23cb753b94d98477b532ed942e6723639a37ad01d956cd2c958faf76585103d3a6c3f305121a3293a2c4b4ddb8be1e0938989175db794eb5b9d158ea81b3eb1d4fa8323a966689dc54947ee231ded57b89c69ff082020df193c6f40b8f758522c67883bddeb01e0150e27b8d84980d3d19c6b0b09a2a6a2ebc451ba8c966f471db194612e2784c085903352e0ba167932b4b694b5c4dcc741a011ed243c076be357c9f08607af0b4d077d041bad5f5d299d10e9d00c0eca097b749c65150a517c5bbbf02b1977b8a7860b4764320d9d46a66fa63ef5b1ba65983994bb99b9e82097da2d4d71683c532655c58955757b4fde8e304dfc06ee646fa3836f
                    else
                      0x67998cf3815dedac5c6aa21882a462e321dc01007716a5c4e4cd94138ce9e32790eba311a4b85d1f61842c1d61e441b0974eae9297cad36efb2fb3e253a47a63c2ab16465b5e83e159fb53a702c5335cd14f92ed777052940396f031c66462f77485013b80100783ea48b493505c44bc237545868c573cb6b3130b7d72ecbe32d893991807878e5b9e4a1977d2b9fa96ed606b4006e07111d8bce7ae9e61003d6bd5a93e0a0187f2141325b66b7a45622023a5190b3f2ade933a521ec1f044c052a0953a19dbe6b25522a0a17e2f020df7822ab8604cfba13b7e51bb85528015081c4ca974fa0c077b558c06037e302255d0d03b888e5825586075a7b6386d96c871182c129754bc
                  else
                    if c < 3 then
                      0xc05c6ba5f3ebf04556ab6cf150402284f403330a6871b062df075c30d72cc466d38ee90f90ecc9e8fc42ba7cf73033e7595472a8624472c8568196b3cc5d9b728c46627a0ef34295b23485441cba237264526ca695d5f7a8151ddee25cd84e4dd44bce861bb05af45ebb9ba28c4bf7d86cdb63ccd55049551102dc3edefc5585e110ed4960a4f634b6949df307d50921a2be60268d080acc7a2b31127fab8d268d181f11135540ae2b6754df6cefe73e802c989323aeb896b782ef8e5a2b810a5d941196d11240dd4f7b9d805fbbe77803d8e61c50df21c439b13a7d849d6dd209b02067ed29efb4f751c510a74a8035dd68797202988611a0351aee504e20d1ce85df1a62cad382
                    else
                      0xcc0e91cee73ab6ca215b7e58a6999f7ab512d258867cc7d447c7a6626e47ce7a5b6a4e6365cd5ca67f3ca1084841e0e25fcc72c487a9ceca2d4b3ed9d7319dbf2b6c5aacac5494f7a5a2e7a2e1a331bd01eae3a0bc77f801a24bf128b0a0431cad678485da850b8231eee399367acad04711dd228fde5e5e740c53a83f23d812dd11a23bdfc0ce6edc3c56bcda2bba69cb455baddbe4c2cc823ea05a531749c558931d395ad1fd02a7a03aafa8f501bbc1af82ef39fc6582c1e455ad6b1b589454abe62f2a1e582599c6e41016626592f78ba0ad6f8472214472ed4432b44d26ae8ddbb1e34d45c6440d632c3470ec5c2abab5758916b3b7cee0a1cd9ddf02bf87426f62743d9942
                else
                  if c < 6 then
                    if c < 5 then
                      0xf3009608173587bd64ca9c7233684ce25a5a5a9d039c1dcf4c25644e68e5b89f28a6acafa3908bd73c8d08c1a0d42bd5eeee0d0a5dd1d471bc4cc8c27ae12f3ef59f72ab09898aa3c3c5325f45a4bd8f3c6bc3c11751b30d60676c7957b09acf3b35c96b246ea2b8eaa34aa4c43d9f7c833a2adcb598982a51abf4c516ade9269dbc57b06c4d070095f9618e133f8191eb0799424be1aa502c4ddda07b966e5c34803f8b4d3e2ad7474aa57c75881192e0d6784b8ec5b4eb06145fb2f9ae0f159c8988da9af56c631e8c7874231022cf55c87906503b5b43628d5f7d256abdbb61298dba4e4a65d9726e595054d9104bb6a341de0ab958d340c4bdf1285c805ac91c9b16c7d5696e
                    else
                      0xccc33c492cd408d061402eb01012c329e4cb5f13663cd0751e22014c51b9370a4c99ed968eec81ecdb1285d74d3640a737b3f34f872a1c52ea70195914d10832a3fb4dd80ed14eeeba65df30f1cee3b2fa28d5e7159f1d2c628acd83406ae1f334a799f25b6543893883214c31445b987ba65339597c3e7a8576a60b2180a879260d8c1ce31dac65ff021efbdc60fdd7da99a374e7835733e1a4d109bc8936dc692e1176a48845748ab5308c7c0c7263f92662c5b793a7ee11d6978a31ec50d1539ab1f002d62f110b92a21fbe1396b6bf2300e7a5ab2b98c6e889ca56d765d0937f64a60c1bc124ce66041c1a9b2578987a90cb25d21a3dd0707edfb0a61639449d27472ab11b44
                  else
                    if c < 7 then
                      0x4b08c8638f158bc0406ce58e54f6f8aa4684308ba3aaf2ea3734fae705cedc05a3889eb58c2e38ef7500650ab131c55817845cd54c042a8136cc8b9e0114296d69408698dd8ebc1d74fa8b958e1df2e960d0f3026ece3a774e2d7173cea7b5c32dcdb8de6d74584cb5ce8389deb434854edb68575d5d72abcd50a13562a80962f77485b83c8694841b9f0c850372a514b86ab8afb9c31ce21f281ec4c5f5efe2ab6326f355b0fbc2a3bdb4e5dcebace70629cb278eb01e3a0263a79a61bfb627b59c8c2f4a984f91d890659b811adb7a0f3662e6c36c9bd4ee0318e913072af2836a5e37e105eb80a18a4a03e58a75c8a6595278dba5922da6b44239682cce3a35291f8e78ddca26
                    else
                      if c < 8 then
                        0x867563582c1807cad4d4982eab82900ca623aaa6a9aa27cc9ada0c2c2150702b427a30f0cce94b4e725dac8daba1f18be872d5605721a2f5ee829dfc7754f931d913e689db818badb46a56e7cce37e9c04547a9c3f01cc493b693b703189dacc284ec48ba6b1b62b51eb81bc6d22c5c0d2a1cb8d1c2b7245a29598d37a0cb039d8e78a9d6ac2006d3176a1d3f2680170b0b23a4985545fa5b331d1648f3eb332885091125b6869b6e0d3cbc84dc5dd73975deb086b03f63d4d90455e30abcce01fb6c4025b82007b050b5cd50bc58a82f032a24bb24b3b3562c90bdf54baee811308a577233ab2d1a3f55e5014e682ee12b206b0b3a70ddc1d18e19490f3ae35a06be97b54681e1c
                      else
                        0x9aeda1be6e260586c82ad17ac331c790ff0b9096f249e84d101cde0ed2e4cdd32eebce8b0b08ee0cd284acd3f0ac838c64d050d3224e96b5ac6c580cf1bd1d19dbf8b50473ba161b113d6ebf1e4eaf4d8b2d8c738016652893737aa30055db8f6fc9e20f9950d9d1655a466d1c91638ddae7553507a70c9f0304b7e2dc37ca2cb1eb476a031a65bac31a78287b6035ab8616f935980ced2d013da48582b911dd1e02f075485cb8bcdea33a37ae0f0d93741842e0d457467caf10ee86dff3cd62f0b4aca05b8db449f29dbd4a3f5604662e296216b78ef9597e6acfcd4a92eeb638d2e7b763c55fa4fd0e616afb6dc9082b96cbb942ea321670b4f00a8324209b071c9f3eb798e1f0
              else
                if b < 4 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0x54f78ddaab325aaf1c6c5b1082792b379bb7eb32632da9526a496f64a4e56b865a244a1bcb2a3c54b2c69aa79b43548e14331b46f81fe37e54986692c467005771af516a52d21c8375773c7a3e4c79dac74df4c58556ad0267b6aa998d148ea30cbbb31df1da7b4429968cc2c4594d605144a4011e853cfc9cf66f0fa3420cd59b8b0af428925aab6b80643742d2b744b72cd3ac8b7879276b72e2a73393efdfc5348f3bed01a88081f65873510cea1e4835b8a11358b5aabb6160e2ae0d97d2e705bb93a1c21124b1e4e2254b94a7b0532c31cf2fd4c6f8eea0cd27812b9cfbb3312d547492b1afac08888dbaaa36072da2507d1b234294ae577cd08581b39b446e67963bd88e12
                      else
                        0x1219a246927442f3b13cbbc6c8a1618caad84169025072ad86ddcf3ebea7ea5b6fbf653a6cd7294ee4331474ed6eb837a48412a0511d5347314977a990127070c68d85fc77849b17d26e6e0baa9681f56aeaae6f0181b80e2685db6578894e5b15f7df8a9d6aa4b2ccb9cbb906020db9678c9cd9ec9f589becc33c0802d08ad405e03283cfc5c1b1bb59b045474a9c01d4fe65d8597acf008751756cda579308aea0e1cb9e2a8edd91db6b463e1347432696270f8b3874153210a36bb6eca0e1764a5e34e63106bc1a25577b1368240151b7b94550c6b0637014d70b5329bc621eb6c12d3b65c5cefb79a5ebe6604c6d5ae45fb5790c86cd564f0addf149388000d3e36de19b6e97
                    else
                      if c < 3 then
                        0xf03d9198638f455d9a69127760444eccd25ab9daec38a2c4e4c2431f294fe50b4936adaca2272cd4128bb295d5d98f185dbc65880bb305bcd974b5ca9d121237980569919dbe62a7b92504cd77cb3f9ca620b693ecfe31b1b66e3f159ee30a06a49076171acf86cc8655c102eadd540386b5208f08eebc256030132425d5aba91b259f1d77a19b01578081f8731290c7ce401599e30aa08854756b5caa3e5300591d59749ed709ef263b25b86a1e66610ed6fb3b3cd1af8ec5ca7a6bea21b8b144cb0e75933410717ad847da460f233bb798dc90c7589ae01a9c09471b3bb14d0214ff01870c6e78883213af171105a21ee278eecd8dd78def2021c7986de3a4acb5d0ead738e592
                      else
                        0x418aa012ddab0b245b241362dddc689593a1a56e295e8c669fb0e030ddca0edcf6922793142052ada3de6aec8415c966a17d5c2f2bee8066490aa4999c50ecb92c6f6f1e2569956ded395cce5f048114339915f1855f354b422e77c56ee3b89dcb13f9afa30d490e07389d243814119283780bc42019e8a203c51bb0de997a5589f1f70a7ebcf5baf8d7dc1e331f215a9dd1065b24e24b15ea0ad518e2946ee6bdc4d532fc4596a8b1f46aa418631002f25686b654576eddbcdb7b5d4264c2a0ee2c910d157236493361d14a507c032da769013ac6576cf710d174585b19286b531c7683bf6cdc859609dea8c1405d905cc74f3f479cb918738cb09d20fbdc6b9634d0ca9a363e43
                  else
                    if c < 6 then
                      if c < 5 then
                        0x944af8676596781283b92e170f89f27b446c7b068571c5b89225aa6a78d03dc5604759ddeaeba72d9820b4212b6739288fb0af5b71ebec674864727093cdebc4f859cf9c72727bb38880d38a2a7297ad3cd457fcabb9966127f0052620596ee6a10243560d284dde7b2736b628902a8b55c6c13f2a17b5aa206d97cdbcedb7c2f8b9c9a3af6d7b836ce64b45581c93abc10300a25205f2fa78ef6f23e84ad4c3a2e595499d189496aef640c6abefcd94b620a0325061898e211ceef84d5402e23a0bd17f94cc875d8bb7bcd4d62d060088b30a6b2ccd972da9c03b479c2b8854d970948b19614262fef58c17ec474b88679c866cc57b888ed59a36380eb3e7a0c8050dc393d9d2a9
                      else
                        0xd9ebea3383e95af61f59aecb6d091fb170cc0f70e55e9c39ae180bf0cbf676e474e1ab413bb2c244a8a0a61e8b7433c18343eb7ece3390d2b25fc337e62246adb0f470d950772cf80b3312e1a1b2df06b2dd5cf86c7c79667f1ab13ac199f9b2cc08776e8ac7b17c62e75815ade7bacb8d6891b4865fc908ec36373f195ec371e6dcc78d4d7e4aa7832a9deedec6db31542d37d8c545ee0b949c43ae39214d282233554e9790875ca0651ea012538bce3830b390d0a9b7dc77a25eb95b81826dae787cd752a4c71d302ec3df2d02ae1965b11f5d84340357cb2213ef2343e759bc84a565b8fdc0c736c40d7494a9528578b2a486e59c965322023215d4b0e62dd6b53f7df6e94253
                    else
                      if c < 7 then
                        0xd774ed2f837b94d9709457765350e176d59ce7b77c192eda9691e5830c1e3ba5095f5e262a7664b811d96aa9cbee2db188a729cd9017c4f69bd12ca88a22e1eaa0706c64ad01f79517c66080056154c2df888e0d9f191fae79f93e84a93f0398a67e815cbd320742e3a0c7a75b7bb04a4de9c01a577f48e60357695a75f5e9928929e4a1c2fa2447774c5058149a1b45a4e7d83f2de932e58c0855b2e261ca2766aa6ad081bac98813060b4ebdd0c612e1d04c81d3a6d42d22ab1f006b51be1e92e4249cdae94b5b8687022455c0da45bcf90c97057aaf0c8517f2a990cbcbc503a5e5a05a5ab9ab53e6d55d54517375e5290bca0b00e697765b7993bdf5a8b62b2eb8c6a3420174
                      else
                        0x687795a4129c119a42b5b46cee80f88aa83639fd715ea1bc4b3546cd738224df248057e4c8c59c53243041ad8f36084c20b6f862a3696da0e94aef10271bb2764c40b741ce3abc9f76e64ea60c5cecf8359cfc41cb1aa6e77e897e1758c0860be9f19c3dece4961534b3a1e8af62da8cea2aa54483ab580040b399ad53ba9aabc890ad5ce3aaaa3f9412475df082d4dd9f55144473f7a67e4bdd65f7e30b8be2776320d104ee7642125d155a675a7e44ca6aed41c8fb42b40b074b03f7b2bd4012b5f5337cf444ae3489ddb5681dd37cd834a972e5403f2036479f8b789b4b448c42c990af65b146e1f44b13c208a768d0d4ab1f002bb24e6c1cd2685e911d3d29845adceaa76ea4
                else
                  if c < 3 then
                    if c < 1 then
                      0xc150372a4551c6e093230c0d2686a400727969768c00369688206b62fab1b819d38a76a72aad62859797264d2f128dd493050abe036f24c0ae9c60a9c7a56436cd31cf234cc2cc80d5fa037a7801e81b6833b4d2ac0b0306813bc9e0e8a226d7161a840f937a6845978ef1245b6682dad14649e3b2ba6649cf75d7011aba55cb8b2f598ff30b0869c645c27855d36431360cf35cb46a8681228a55682552a82b05f9df9b16a9b45a27cd692c07859137b78cf541e2ec92c1e94eb438986811870d2b90570b912a4efbf047d2a3ce25dccd12029c05af980f2f12b7c0500d7cb989032cbce8786835886020819b3e13f6dd134383406a0ae0350c01d56f9aeea833c0be1e85a164b7
                    else
                      if c < 2 then
                        0xb8e76933b4448d15b2ce9d0db0b71eecd83adc2d81a70408034c5dc787b277b3f81160c1f08932db1b1c434b452fb4eaee7933bd65145102f3d79486a849dd782794c9a00b2611f82612d43bc0d7c8a111bdb78fef39a100fab801f8f60703cd296c53b9028301f9a4ce8ce6ce96b216e31315440eb8c136859089a9ea16136ac9b87af6acf163e2dd3a29a9fc34e843939494b9eb29a82d2454eb0971e0cc1eec387d0c1fda5ebbb9fc5b4580aecf06233e089d3808f18cbf1a6ca5d37a857b8056c59d76b5568d485d7d22748620eb808ea851718c07e709fdfbd2e98c8f612505bf1702071e2faa753200535196b2b35c7a7c11579835b950c4ed728a28a0e89f48751b079674
                      else
                        0x27406660b7eda44958800e978b0489b94897402438c5d362cf14b440864e81336c817a01b2e861ada81e7b3c371d2acd34fef0cd6d6b7df598ec92d09f71148931a6ed15b350b3ab62d88fa11e991b23f39d1ccd850c55012e34920889a5a5ca62d45c9419f746b0c09c02cc4c6c00230a65d0493c34b38aeac48aed42fba9d1b2af61a3b252ba858046bde0b4a7ce08cc168979738277541989bf0d5dbc3837aad28074f4049e7c1477423a196809436e23052e82a8d5ac35b64abd48a9f8dde9b813a6fb00a6ae573cd13cd46352a74ce508e65299cb2f2de534c7096bb60491a2f318ef021eda930ce7915c54e58273461735a3504d7b8d95fb766f932cd231b8e00a497b3bed
                  else
                    if c < 5 then
                      if c < 4 then
                        0x7b891ea1887370a30058e2e5195bc03ee207285d406ae67182c437df2c76f3bdb3153657d135eca97a1142210655e2d08d88f7616dab7cabafd864b9defa37790874580e1c0083b11d3b1d5c3cf33d66a5c21f17c9966a15fb58391388747b6ee00d223e04b0ae954bd0228deb3262da7ce14cb240e826a62b66e055983c8b11cecdce65ac79eb10ea3b520d96086b8c0dd22beb71b0d340e2c0441a48e37120c66d239d9b0d009892dc280b19cf9f82d4436634424ab1f111641508c28428245873f32e3656db6e9fba0e6ce1dcd1dcf72f9d7a1ff10d6bceea27b8d5c5dd07449e2501a5d9d62687578cf12c307ee9ac32f06886da1f4c6b623c0a01d5d6c291caa7846156670a
                      else
                        0xb20ecaba0742ba7264bf71fcbd75cdb09a66c85f01cd437b0929a10d9bd18e6cb7547cb6e2c74aa32368e35ce83b5b4ba502ea2120797e0d860896a9d093b523354522d82edeb6ac79e8b6efb1e6654a56ad07db62a8615313ac76dc4ccf3e8e23cc125c29d46c65bb3a370b4c80482107df8e971d8dcd7ba8ba57c18b0d46dc18a7872cce2866e8c62c48049d4f1eec76db00dc56f908c3ec3888d75a66e25a60812763af668f07cc2cc1e0d3f91041fbbb162ac212591f94ce19d092e7be8f932b130389737d91079f20d3a422d093a16a5a830cbadc4d6445fc8f24fce0959441932c5b73649a3b63d69972aa250e60aaf50cec01757512a75db96fac9232595d6a6155be2ab6
                    else
                      if c < 6 then
                        0x70706e2f7c225a9b6e99b8b4aaf0ee2db55c836f386a0137c65a6aac01dd702e3b374d602392efcb45cabdb84db835a38ac3c98dbecf90a0977d4d0945e500883f213ce5b3f312e5e2fa9ee226848dd5130cad567989e09a302cde97059c4c43a519b89ab58ea3883ab61918632598ac7a59a2d01428fc474896ebc002a5b3168c1920879ca434333f0c0dbeec6ccf0c879b64cec075d85a8dae7a911a6402c40e9ea310c303ca518066093e47a2d2704d9ccc018a4d0de2e6309cd24fb34da19e34060918f835854438cad851978b4afaad42abdec603e098c0b2d66ee650dd7986ce9e1e07815d8f290a34137d691feb3579ceb6462a8953d52e2ce4a3e4b9bdd59d6b1370d0d9
                      else
                        0x7c869f5715b4c716473a0ec957cc48ac6148d51635cc13747a2a48918ec14365e6b618f4119610c99bb9101b2a0ce40a929c9430f2e815cb5f2a7287a2d8b4b64e0412da9172f18aea7dd9318069c6de67533b94922ab3488b25103c278e766ff306dfa875512f60faec95df737ee05e511dc498d1e5006b3982bab394199e6c624148c226c7735a69d68dfe07beddb854736eb8a67958b343ebaa0d5437150fa24c46d2084501384cd4746a3572a743ddee9a533f876beeb708d2b9a4e2c4bc65255c012526918c2913382ecf3b399361f40707b4560c7a0727b045d7441f9e79249cea0e762424ece421065b8831ea5509788cf13949b4b61fc8433e67ef0714a4d6ae2ea79a19
          else
            if b < 8 then
              if b < 6 then
                if c < 3 then
                  if c < 1 then
                    0x7a4fab77119247368445756f08477210722570c0a4c5b2b09840db4809fb8bad5b49108532ec7d9dd025809267aa988c5340ef0480c8f9e19dad5fa60826acd61b961549adf2b4d75bbdc81192ef205609c80fb817e239c9cba6dbccf65847171074942b13331c46d2522f1a9653c623858c6ae8f2e4aae84249f1b57f1328655b8da525d319f9eee2f24e1e2eb3d8268dccd684e8cf073982ecb575bad6caf55d9cabaf5a54a1ac1e56fce5b3262f55d44209e093cd391a964376b5b61d133532c4416f5d2babc65a5f71ec9f3aaaf57c9df4e2e7c500ba421ca7fc89b60f6a42faea039460c671ad05e15cfab86959361524c4752a649ad7c6be2bbc3e0c9042ddbb5ad2561c7
                  else
                    if c < 2 then
                      0x5c650ca1ea4138cc0aad7407035a95674b9ac2fb67298a40a12b8818fa3b2ac469b335259c830134a89a5f3e10b081043a52254445c726d655119a7a8cde8b168e8f382b9c42f293d679ce35de4aeef29a3c03d58b462f0a0d159d4679a55cd2e9cdcc0847540394bce5aa4a234d68acd566f0cb0b7e851465b9ac148db2810f3856785799545ac8ed2f61180f84c79b6787a98cc138eaf5e33aa7ee5e4f3ae36a2499cd28ee06441fbb566c5c220945dfd2a985142e67b0b044e25b647787ae80cb32cc2d0d18bb5cafb7a6374e5b60f260205521da8634ed0752b24bb7170cc3526bde28cd73e4f351a44b345c2f186638fa7e96b450ce1a5890a6a7885aaa71ee2eebecdfbeb3
                    else
                      0xe469e4db15d8d799a4991443a0693c7fcde794a759560b2d905b7419ee5916c5d1b34bd11ce3dc2c0562c25616b53abb5482ca4a927b196599355e646320980db9b7af6e4705c30ca61ed3d537c6cc63f52508d2b4e91099ad05b81b0fbd5eb3821ee0b41654c736b57e1df198c6535ac55f4a60b7a956d8971e9e3e43f8188e0f4f7179429e0165fe79b9e0f944b5c4a866efa15591494415a3a2542d9d89c4667cbdc2c6c458a59d6ea21d98163b357254e404ef14e5d592d47b091e81c656eb1317c9d413e088825c2aa3acba2d7b306375c58ce32319af54addb1744014396ebc0040fa86aa32dad655e263f4caf890ac3275c9807749f81c3c5eeecdfc6187742245cef82ba
                else
                  if c < 4 then
                    0xd999e0b0bb06e8660c044a42e54521c664678220c1156003269ca3dfb8f4af35975d9d6666486d31a1c490e367bb443e83cec3cc99738765c9ddae806e8baa39ed556074e55d8946b2442a8f4acbf5442a33d5506d9e709416182e1edaa386d61979eb754ef3360e35b3e9bc4f0222312f8b1234ac89a1129a85550cdd175646936a8735c61a0a3bc68c9ac1f056a2cbd301aad4d6d21d9583d62c6cb0e031ccaa02e2e41d1580581b05da0ecebef1d4e4a4194de4e693f8b9e633191877bdb50d0505caeaa443183de0d724d6b41009277b30c054e7c29adc859e3b9dfe6802cdb17c8533129be5a0bbf5e3c7431217911fb5f20ced1238c748534cb8bd8505077ddd1b6095e07
                  else
                    if c < 5 then
                      0x775897d3054457c702413a9840fd631c9ddfd10b81d8e6266c9ebbd2d2415826f39d1513c86ae5c3ad453ca2e18a7950a259de4681784bb607118ba0a59de0bc014b529527ada361aa61f734f43501a6b17fba01818f3a717e049972498a56b20e065c845ba0135528cf631e0d8c108c6064829e68645ee6eb8f12c855ef5c8bed60ae4f4b3c2c96590ed9b406359bf3ed6b51738083e5a955e322e0b443b85c6161e77da37d5a4a88c49e3c60514710e19d135c7a8df07d08a75e1e2475b4e45ae26fbf98f5a8ea83ca187ac22b9e22f8937e5f073607ae5774e8abbd00e1aa51119c8498d2840cf7fc8ed1f5bc77956902854ce65ccf745263988a56b8c324ad51a2082c84d755
                    else
                      0xd6e799a8c21630c62438c06fe417374b659745fa5a8cbbd3d530f9b57a9423c866c4298699a0b30e621a3d65eb142e135a0939750cd18b4e792e6346aa703c6d6e17cebdf35d129d76242ff280f9d471b7d5f3cf435cb61069aca3617a54d0e3aa1eb6e6243b09bde527496b04394070deae6ba5268b62822867f556d0b4bd014b8c12d6619de81362d83d949a8c95e3594cf0d2beba722076e71a78cfad76cf5f1702ff2f9fc153155cb43e118fc86a378f7cc215e434ae53f9cd58f970fac7ce9714b553b3216d1495062a092b69b03f355a008bcd3e1e13b31c275a4066795495b4646df5cf723470b494b8377c4587cd59bc2de9a58c8b700971850778e19ad7d9a1d0ec59f3
              else
                if b < 7 then
                  if c < 2 then
                    if c < 1 then
                      0x13a9761c52eb3700fb6765f384bdb6a7c84e6cd16d1a4b3e9924dbb703c5d096fe2885500ceb472e2e260c2f38c5d246e237bbe99621a26f09df3d384f33b420eae6ade4b88d2783f29e895620d004f207cf70f5075c71d3e882817cda0d483bdb1c152a2d95b7c9bdb8f3476beeb50bb057f27f6b5394c62adef4d35221eb5483a6480be69a89ee8e3e0603650ff21655a5bd8ce9ac11224e43326b4d9b19b8326d99067569c33db7cf414cd4371e31e6f19351ed4a676776662c86a5ef1eb9fa457ccb4dc46bece7f324cba40d37c078ad97c30128c1b25f5583b32292a28d445ad193c57e7b82708e074795cac4c948799a1237a1434b5b9b819c770fb66422a61daa8ef6664
                    else
                      0x6f78136b53e6a918ec08a8872c134fe5e5f630dac2a15501d73a7a521b44ab53a9b58b46df847b2de8c80c609e5b4d8d5951ee7afb2a968e69169ee777310f6366de647f11170e8e25b68e8b97b5d83e1a064279b604e6e5be316f5a13a70dd79bc9ed21aeb684d2632315e5bdfe451d908f8d568879fe4c92b18a55a5a09f5966e95bee71a0986e05320a562726fdb5f111008c9a3355105d6aa29f164e767728b306fa9aef9c64668ba03ee15e0875c3d149f1c2dd6e481caba51b9462f1b80aca05d590ab424ee47dabb026612776e0c6d83132e153d046b6a2837312742e3ccfb6cd7fb60f7382c0c1b06962bb6d4ea7a1388e993a95f41f90c2094ca47e45106b8311e71176
                  else
                    if c < 3 then
                      0x83ca0169a7a7776758b0548b64aa887d094d6ad624d6f4c02cf5c5b46763ca1eb5a9ac296a8c05ccac691101f5802507a7798d6375ccd416b2167a4069ef0e313e067ba4adc5641edb670f3c2e4a8c3298ca9896b5c3a94ada01f013dc4df16e67b11251a8d631fc4c7c0466aea51358c9e35109a9c67691c0c28b178723eed1132ebbe037cea7a0c74e8600d091aaaf0cc306a85400356043f2befb40b197c5f147ecff239a0bd0dc5c8c83ab4c8a615d115ec6c3c718b6bb18e388edd6330cf0e676944afc9110da2db1758256c80b30702dd014ed53b855f26ecf042cbed21d9d3c5fadd107076722c93de4d94985d579ac4ac80b5017924e81504054e2659ca24dff06295951
                    else
                      if c < 4 then
                        0xa35333c5e67ccea958574948a962525ce9d1dac864386ddb86788f1c1831f10babaca562df43acd63148437f05d16a3205d730d7b3510c3e8e180edb85aa6d05f1ea57792c79ded5465a8f706245dc9c16d55d1ea93964c9f6a14f10c1e259377cf41ec9a760a68adf49130e327744e54cd2d8d404b9d7148587930e464b94d7cb9ec6613a71c8a9a2a6cf5a736b010edd492e115af6ccb22630e8667e855ba73e9482c230202a2e9b140197aed795b59f5d8620043d43454b0bcb82ad8d36fad04e60052b3a6fb8dac04c335ceaed214614bca197b10dd25b1e035e6a3a99b5646e511f65d6813206f92172d0de63690913d0652c835ec017310f3a2c89271dc8c84e9cb043cc46
                      else
                        0xcd1b4c6a56020ee29db97e2341be12371f1ee9e7d0b6512236de77dcb0eca6f998ce6d53a5c499069564f2869a50d55a757ccbd2da54a632614d750006b4afa15e875c6bde6101de2d062a9a54ed731a977b6677ea3d801ef6092dd61437ad67d27d6130972b602f0733292a1cbcd8578dee6ccdedde0d33d1ebddf1f9b07578d50104a5344688188088b35ba0ab81c6aa04b6e850cb0f3791906b2cf2174db0bd3b65c341da4e0908ac6d5ad0d09754ac30497b2219cb1949c61d5e4856f7c36e9cedf3504e8f11c5c5b30783581f946f0a76f073006042000c238e4c55ac26ce4bc3ca32bc0cd825558b986274d4110564e8e7ad48a4e86bd728cfe9313788f95a813e50004296
                else
                  if c < 2 then
                    if c < 1 then
                      0x5aae99bab94c34e6150271f55bb36616730e99ad91842eaa13a45a784c28105a12de2f2a661b95c4ea644c46634022ee67c330c6bcb6d64c6fddb0d1cfcbbbe9ead1ae279d7b466317a9b84386e7536cdf8af4bc2b8b8d5d76690695aa1f6ba138e7c838c573dc44d56150c1ed0249777ed9a8d7158c2358cd7ae401ade29588f82726f99b54b231ab377a8981a89212ed65fba7a58875e42741bbb515c623c808a54769ce18e85bb5871459f438d310a726876726c0dfda87e16eb961b1d9e0b8753361fb1e91791a94234e1f5d0fcb2c00c45c934e24122d2bdc8b14cbdb6ac5591c70150812b7759e54cce332934d5fa2acb2595ca672cdb171d819a279cb0039c309d0c59b95
                    else
                      0x278311ba5e083ef2f4332e06a6ba775d13955bb3c474db359f0bc31a6163ca3705e9c14bd1ee07159b2cbd952a4ec2547f35d316736f10294240e4664f7b8628b4817406f59cba7bc381b93a55472514d7210e27a50a6a90eb9b4891cd0a2d7ad9d5645ce996c6c1852a515d7d768f502ef84b2863415ab45bb6f539a1b63d19ab64c81e99f4303d8022a936dad666d5237c826f9b50a786a598f344115363e1b4ae791700045d4b559c438503e990438290135484ce0c186e681f900907aeb2d47d6a63799a9a256567b1d9354c54a609242dd9734c20b3b1e8827ca9a3b45182647c7296d02c603233a02efa85c3481b3c779f3d1cbd99ecd98a4341cb32cf491be4fb202797cf
                  else
                    if c < 3 then
                      0xcc60c4118d4981465e34c4a708fb486281fa805691d8ef25249e3351a9ad87cc04c217c5d7b0b92624e4eaa0dcea5e63dbadb4268ed38959086da3161d8198a2ceb4a28522b811485590802202d4b70e2d3edc843a856894889ca23e0b54fc8fa2e0a335b5aea12018588a0a58c92a92125a28bd60dc02a119e293e188e92146dddb397410c55a2614e37ec5477c4b945399634aabf637598d70aaf8b99403f078a7de242aeea580213f37ddc674a0accf34b0762748610e6c378773440da96d23a3d34b2eda0f61bb10e40bb624e2ecc90a87b90c31e229c7174b72fd673ed0f31e26983166bbab03f2112127ee6900bef76383753a48d659810ef6355e632972a030dd7a1aa28a
                    else
                      0xc775aabab2b45d2277bd1167eaabb037b82d3370e8b80b32ced0dfa6f378388064273b8553b12f4c079109a0fb07067b21a351d1f5de81d15a25e29d9f2446372819968a4d4f70d27e316573940237ca1fb44477d3a50c84004c7e17af9410ad78999f3e686174d6120a4531b85037f0102980c7400273628bbdf4a5e32a8a818d1ed61689b9488b989f4b9781de45b88e3961043d4dd86a524071ed8810a08d0840807a595469cdd51c65e857b800cd382979487d3107ea873022a3deb18a766e47a932e593510414e395de0c25f09ad131af1f0a64d3e02f4206571f38014f33e5082adf6f239c57062fcaeee1f9f4a4c9999c2951635982b34cd5ae69abe788dc379c770e7b23
            else
              if b < 9 then
                if c < 1 then
                  0x4343b5de68c54260db3fa3407818afce8eb3b8eb555461295d4e318571dd14429eccccd7f2612c211e803532fad19df7caeb2d745c7a62d644ba4aa31bbf2f0b069db0e42860807526fe4a396a054bacb998999d73660397ad97d946f663918641595e3d185bd697bc4b12a9048516678edcb45ac3548c7a791eef046b107ba5eb09ad0ed8e01ef340aa59bb181212ec0fcca488d409a69e1ece739731c7d29b85af072e428e33f8866036dcddcab469663e402045608a97025354b54fc91dc8b2a6a4aa2d27031b9b69c9d33a90fa798873d71a3b0ad4ab9a46d0b424e4710662b8e62a31e7bcae9ef222a74de2302b46908937279f7a9419c9842eb9b42490d5e866489aae5d8e
                else
                  if c < 2 then
                    0xc0ec31290c322b9acda0a577c6c69f047b03263d0c3d9784a1f6273f0140b58731bc5d23832d5f179ce66a94ead1126e121e6995ac5e80baec394362efb3ed4b6c046e29762d2b9f2477f37d5c33a77b102ad4478f0400c1d3c7a432200b69ec0cbaf2dd88390980ea9d7d1399a3619eaeb76b7072817ad60d3e9b34720de7362c59c9300c496f14ba1c711420b37ed2a4ad7b44e8891cdc8d6a31e89b873b0da5cd0110750aacefa4c32fd25642a5fd94ad42837dd939a50a8a5b201c6b47555ccbe99a7b58d2dae2cd565c614679a79538364673875194547cb71cb10d31fe58d6e4874970c954b2b84a3ed47081dd2789625a6e4bbf0523a12221721d87e423e2620a98982063
                  else
                    0x564c3a465800da189da2664ac151946a9636ecaca8e9748be4798c85214538e659426743ddfa814657f0d215c2ad05edbc77d6d53172db9788edf10b6a850364863bbe49e9be69a5cefb71c20a585042529876c359a419303a05a9842a86b61ec6d2856fc6862070ecdbc8c38acbdd253f2a2e16e58c3634c4fd277f4aab872125e2d55b99a96c97761cce37d590bcd9af0c752f329b0a4c93f35d85ae14672f2896f385857a9877a130c3a8b38603ce0b56da5d11becfe27ae6058287f03c2648683a8784b2dc51ca8055ec1d1c68328f1c97a566148de5cd0175d93a38c79dc09653f2b960cf5db28929901153c1c4b3891d441dcb4d9828ce696c6ba9fcae96ab01c80a7ef88d
              else
                if b < 10 then
                  if c < 1 then
                    0x2e5a2de71bcc0950e2438cbb6808d889d346ea7cd5a79971d48d644b8df859349060cc0ad31dc27d50938d526fc4222018da17e720999e001252ed8b2f96f71e578447c7d11386e18092dca3c66ab58ee5252cba8baccb1e8bc07f00b2c353ea392157c0293629f85d351a30b766abbb4d0f79390a2812905c295b8c86afc3132f716df8427210897524bf5eaad29686b009bbad27641fc1db060c4071c8b5e56c2b5141f9bc06ad2e94ce9c71256c7b449d494e12980abab135ab5b9813262dead26f519681558e957187ccd81b998f62b3313942c2b14c3e06e465bd1dd27461a49e768260acb432723c9078a2b402751e035c51fa1765e596ed2e68f7964a6cef486d2314fb23
                  else
                    0x4ba00a0ebb6128c7a0cb345197385522822832b339b0418df3a50cf37b3082782639917cc565f774968239f4ae5b6e8f1d04491a8cd7db99b5da54214e54139816cd0778b3bcae1def4bb4c6c12d4f26fa0c0a45c9f9d1a0ed3baa5016022d41eee56932dcf0daf22c4c699090a9267d0a36a0f3ee73395db573403669a9f39d97a366eb4910a1b63ed6e5399988a4b911dd513914c0b0ac26e2a59b8c9e7318c7232c15992ecf312eee35bdaa3527b681bc434b46a38bef95ec64c66cea68cde596268ef085b0086a1a07183eb6d9d9c728831a6cf3858b675c3347529dc6cba33c2c1411fee4c29ca1f2c20adf70ad5eaac9ad6455ca366ed38727a87b8e7a6082cac2ee630986
                else
                  0x18ce1a7aa01fee43202b12d2a6d84705d1283ab0f2480ce335fa3467061e12b08927961552e34034f19bbaee7a47912c7ce8b52af2bc44e45bdd532dbc5cf309d4e2ab147a4f2b3b7a74c42df964ceeb869b7c1fe9a4edefc64fbdc30341bd9b3c7a43152a9acac6831691191a352c50e1c32350604e8e266c71856740821ec4d0c290332e331602e631b19e5562654291fe27b9fac10b648a300733d52c5a9432690dd32a499d643e9a83bcad95f095a71a10277e5884b317fbb8ca4bb6e9f4936282d8e5800757d586226cec69ce9d857714fdd030c617c96d340d2b53c1317a3d82128708e5220d07712b096d2de1b93be62f9417df55fc2dbdb198cdf9d530cd876ce78c3aad
    else
      if a < 16 then
        if b < 5 then
          if b < 2 then
            if b < 1 then
              if c < 5 then
                if c < 2 then
                  if c < 1 then
                    0x8ea14697b8d55e748e7846d1e18ea56ec95d714095293299823331ddaa34d8c203e10190e8a442e8e3eeabbc068ef7fbaf7d5f0676d65722719925243e3a9e249b2ccd7b0a1e44fbd36d618c7eefaa8835a7a37a6ae9b578ac766b2853746312977c2672457b258c55397e0359b7736c97768427b01e23dd4bbaa8951742c26ec8bcca030b94311194cdada484cabe03a3612060daa7214b63c2e55bd913fb272b73e1cc8f1196d234cf1cb422236824f5493c813f51d7b4b7237f3b888e715d80ad60b623c719e1e4af10c1cb845b01f06daf4c33c2bcb39053f27754c5659cd113a0cf352280cf52ee634254ba0ebb31d9b518a7c1dacdc10697e603a43a453a0c792f2de6572f
                  else
                    0x78a2b8cd3deb031eb25503f351831b110f2523bafc62688c509b898068887dd7b9b6122f38c2692c9c7af2bcb7f077f3341c16da87df1a610c613217490d2175fa863b9d15b6d9c4737ad9e93c574259b24d9d93c9a9933488b7a6bf31250839c1b29ebbad68e4faf792c6836885194b2b8dd23a7b42fa02674b51b53905e9c911bd27c9e9e5fadd5486db552cd3046910de9990278936a13505931e0aa834e96189da4145419eef45f70f009c649893aeec9381e56a22af1842e5866b2731228b3917a65636e82b3711905735732dd4fb1d579c34196b758742238190a62de6e7f2e0b8c14eb788d7e49c34b1daba62bce68b279c74af909a434730e2382984c3096d78e28b3cdf
                else
                  if c < 3 then
                    0x9b86a714ebe26d728c1fa5046f751f65d19e9e5346943ad5246538af62a54cb668f2b2e6313cf2b7166fc4d3c816a4760a5b08a3832554ed0db2bbcd89a453c735b7817b0381b16b3b4a0fb16cd2a5e4b71cfad7aee1f7aba2b0e9c389813e6d6a6a35ee4070e8854c08ece862e79fdad5fb155789aedb42c0389d3e508c8dc23ab248dab2f4171466f07dfe1c0a1ca60398e2b14e5168b957176dcf68d2b1c7154d55c7dc82ce4e5c82cee3befc31e2a5bb8858a42cdf2b2d9b12b9675386e7268a84cba28cb3b5289edc1ae10d519cb6e91b23281087afcb8eaa586cefd768aa5d09e61a297342841f945a11448dea890444344b1ccbc7b614f8c134e310e8754f81f653280c58
                  else
                    if c < 4 then
                      0x48a1c90f1193392c68ef8a1d183e370502ba1516ca64ea460b5d6a18263324b20be831fbdc767ba4a4f41cf82d4ac2dfd5c4a84589dc90f5a2dcc380aebacef137a389f35c1374eb6985b0205220a1f318bf2bdc0658f86ebb4c4a2c2a69665e2c6bea45ecc55083cd8fb596f00c8dc7adec7d20d824119d4ae88bb8fcee643e03e639963389839e33d736ab37db233b81de7b0f2dd9ead6d6a2617697995f9f150e6742754c63d0d124e3ae4a6170cd10683a69204a4753a2e528c9a7826d4e1803a3c23cd693874a64d56b806ee82d93cca71e79f0f9aa688ec51f20fbb0fbc5297b878917df2e9b508455716a8085445d9d3901871aba0a0b44a5a017403ec806ddce3043cc87
                    else
                      0x3964cda382c729ccc0b71ea179f4d28c909a1b128a464b5b889f3474262ec02ece402291645b90d74d969e7aae9bbc121dd9e4a659b4dadb88774a3ab78506a9668daa4027615c4b4ebd40ee42215b780d6f2b2e3da78d356e5489269f1db72edc741cec3b420f1dfa1c248b2068f2e03db01d79d17f90c79f1bf50739710e174759f5acc01dce34d8ebee25836e310ec212b47f6215acfb71873800622ea3738dd66b6ca63368e2a1fdd4a6b9d0d7408a14443599f3171eab745b9c3b0c0f2b7e9705d733df102025c4f10887b38dda9aa70a5b1c9701019d290c4cff3c45f81ba6b422ba9872cd222b25e852e410f8c6709578ca0abae216a285175277848c7a8cda3be9482c10
              else
                if c < 7 then
                  if c < 6 then
                    0x8fcd97612eaedbec9b8a4d03db2d7bd4060ddda238e961d24acd539d24ca4860d7993de20548e6c66d038b7763bb7aa3024a8666aa544680feabeb7228b8a7c07586ba4a2dcb4b70d05989d860e3327a8cadcd82af48e336d8b41996b86a3f3a1b5e4258b400d91ec3639024c9e368a00bb320aad59fd6d2b3cabb81a05a622ed621b4510102e9274f7800e612b61dd0e4da25327980fa8948deb506124d66e0422161554439decca5a6165af2314279c56bab3455e5fa12983d6289ed6c1ed2bc2dc4285595e015d2c244302098ac27deb5729d45fa82535e52c65fc37a71d9001f26e8ce4e2377ea73533df437012bfbbaa68ac52ad381b1b745271c3af2670242507059e836a
                  else
                    0x2613e1091cb942f6798487e42e8bc89afe9be699240a2f360d7ed6b235b8a8e7caa6318034cce2643da00722e7acaa1bcf2d8bb12d1aa348e3299cca2248c3db3a9339d4edd2bb09cc6a04708e6bea935200e70f067a5582d1680e96e7420c52ace06606f5a261b240c92adec38a8648765d3b321d9a575810fba107a41db8885199e592f1cf174ce3f73da150027499b49077d96f2ade37c12237db67ba57e6a162793a0209ca714d7b0d490b96180b8757604cc9a360bdc64cdce85b1e9c21493515309b8f85ce0026ac6cdaad4e758b807a99bab50d08b38ca47afad0a8d4c969ff26a92009349ca1be6b850a8b6b2b0e7c332dcdbd8277e5915927615cb6d7276f57f84e2181
                else
                  if c < 8 then
                    0xddec8eb682742c8b3733795c255972a89e5dc54c4ad789cfa6adf629c5d09cd2b91858c564bb4303a8d1481a9f428de9a2eb12b8aa717e4699b878cd8b60a241f40c6ee1471112424d5995ce49381bb3f358356e443a63099bd6385647594d981adf0bd9971db3677c32ca96aa14380d3e86cb3dcfbb4efcebbc9b9dab77e21d15ce2571479ed1a846b83f0198c4e73777b35d88ca9a2d02943c5d7871e0a48b60ee28dea2c89039cccb7594a9efef552e72a723186ae9bdf07c8c016531eca06d4479de21cc62873a0d5bdb92009a88e0d8ee3dd8623259d5aa04bbc55275b3c9e88436493aa2db12340d49acc5c804e90543c9c4b70360c3b1074d69024d2fbabc0717d40f38e4
                  else
                    if c < 9 then
                      0x26f3f0c657b9dd43554ce8ad56a6271b41ddd3294748ba564b79b454eb7b55bec73056098157e2e7c8507a45763306cd5bb6b386452e762c8ba0c039287926de1ea16788698ecafb762d5874c6382c0e361324d90e43b65dc8f63dc6da3b6b15cd9efaceb428b09909c01d7b2cd9b0c8f08bc4272891761636acf7a7882c1f4567726edc6ed415f2d671d9b5d5ece7343c89ea14b98b1a8ce799936634de33b0c292860b22902c3458e45c6aeba6e75e4419098b06ce2a0e9ada7736c6b0d8e361df1729f0acba073129c0a16fcb1a16420be7821d7b49a36dfae0a27a65b8e61a16d1ab12d4d37b856ba79ec98a260bd78e6a152ab122c6cf3de9b46930c435e0ec48a300171bd3
                    else
                      0x136e07786f88c8a0b74859a258003ef8e196e2200c4f260c34b6d770e496a4c57d06256daaa191f0903ceb6208ca091203f3b260b636df85d2ddc12bdd30f5dc67199f091406f17cb5cd17f0baa9d9c38c283b526cde870031631f611ef4810830c905db7988f859ce0d33ac37016b59616b5e0722c73556d64f669df39ae88ebedc9f2e1bd1f7e6ec588dc5f85a2e09c157504d4fb3457e5225296c0244408d6b45c25f534ae8131e5c4b264e2a900ba4a2d769d586547c28600a0a63a9a27e4c7fa9eeefbb009c833215cad1ba62386828270ab5bbc8471124d1d0b9754496f1f32d9a57ddbc8cc7430bd13c92d187a204d52c647f0b3fcd647fa56da377d9d1e08b47bd495e3
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0xeada8b986b53278187923200c4c2e87b6a0e9445fd5b45a16723858539dcc13c9383acd22c60313b7b3d523d6ec20e386295640269cf2c1c736635f5252ead5ae9788070ac5bcb912f89fc19109af68c8c47b5b1eb5f58c3bdb4075c0ae36dabf88390dd2e72da6555f470070668967a5577f86de9a51f7061d5b6bb1c0a3beb2858c6e915502bc9baec56761ca82cc1fb510a6f4f4d92a29b49753c4ccaa8d35ab144bc93411c2ea6846b662cf7719922ce17591728601b121666157311c99c0a7b0bf9326b550eed905c650ac928c5b572bc2156cdeeedd4ac6160ab464282a26e2c2a1a9c0a00173393300f39e179685d93ccf150a34515b670476dcfcaf21c0c56a8c8d9e10
                  else
                    0xaf71900248e41463539ad017da342b969ec7af0e9539c5a62e6379ca1bf04bc3b4a14e57dccbd609e9b21298c3c0d474b5d422a16618423a6ad317c766d5abaeac3a598f07ad3d6dcfb169b21629ce69616cddf71780f9e307d3e4eac2008d91cc886f440d071b8ad165e4d869434c8a3452c83f1a5edd4b536c624c315c0529e22f64ac7b7582b9ad23eed84a8c541fa0e44081474e22121e2473724ad29d5e3879552366225a65d29df5316f19bb2bb95a99b21612004b74644a68479021a5c2f168117e6483bcf30c40f8ed79cea6c728ef7bc47f4424629ed209e9ccbc8df43eb5d14d5280449b2a01e0cad222b8f2cb8c7d9a68dae54f09a7f7ef8bf67c928ab02b0ccb8c5e
                else
                  if c < 3 then
                    0xd36b51c178302b687a2ea22038d654c7866b729c7cc7104f5618e2ed66520a1786e5a10a32aaec0456a992a21e863789d5865db7081db9f0a50e036a178642e660ef490bd6df092ddf8cf4d1d1891582dd73ca65b3614f6afaeb2e4ca38543725f366d3297c9895c8dbcdac92e23badf2b09148bd8799aaa14641dde4c8c91657634c4ea56f3953474984d46612886ed14014b5f49b94380b47345736972f40e2a78e624236bc4cc2ae8e938aa4d208874a6e61815ff1644c649a5e6784c7699d1ced2d2ba0c2950904314870db1eabcbc34038164e7618b915d48ac67083ad5e970cdcc8d62afcfc8314964224389ce51331e3360cf35307555fa121d41eb9017d62761e1388be8
                  else
                    0xa099ed743d92cd7582bb8453018126830ee2367e4da1ebe175de79bf22af1b0d3c6527ed34eea63fc2f40e4cc04dad7b9c8e80516c452c2dea260f23e71d0849165608dde9efc487921ae7623814e7911deb382c25781cea4a41e6d3d0192dc09c17b2a625315f6bc504aa03ba4e1266805aa0a2a4225eb1e47ade7d03bbdcf3f8451577b164aae41bc84f347cae49af6826ce94b1014590f11fc36a1665c76c72e1690940e32ac0bd84b1dc86f85af3472e88843c5ba502d9a16f335488705b713ca5568d6859d05e8a5b899227799a46364fb3051ba18cbb5cf003c8d78cac52a6d156e114ce51fe1195998fe21443269dee18d4d1d2344fa9d01b611901d9d4e7336a12511c05
              else
                if c < 6 then
                  if c < 5 then
                    0x59824f289b739b62cb7459d80bc8920e4b6c6a0b81cd0bd0c74bea959b4f9a59da4b53b4d45688b728cfac57ac93692e258e1da5705cc149077f486a3e99551d73868ae6124168d0958c8ad977f900c8e1f325b5a12cfb651d4483691f0a1000bfcb82c4a9086f47753f239564e3e38f8c3bdf6ea6baceaf3c79c0dd32bc8282410154bbe40e83ee49e546931a6294f26036e7de7be788279bc35d5e6b124db9e1b3115db7bea40089b124779bb12cf3bc45530c5a7bf949c7779233e7e8ebd4577783804921b00b2f931758510256ef83660c33e5b599d64d634b66494ef13313dada2f1c8666c83ea9f17495675b677b78417bbc9e8653722956a1d6cc8a15074aa715056d7200
                  else
                    0x1781fbc3722116f6c62e0a9aeae271be6513af527c3c81da9b6dd5b5925d4101aad09c858734ce46f5713e34c349aec65fab338128e6a306172ccd462e2499ce72ee92ba6fcf77563c2b6a8e473b006f1d1d8caa115aa6be8c9db17ab23b2af1c7726ad6543543201c3566ad822251a191e0d723cdd315d8daff00425a400a20671d25b83e600da5ae10020b7b49b6c93a9c882902eb05e85d3a7dbc6f599c8ee462e650de29d53b65e3eb2e6b50a9e942d326de888abbe10dc153a4ca7d4c509c828c5eca0639b5c7d9f71baf0002c0e4f12b810dd003b7d72cb06762f45aa9e969d150d98a023c27627eb3e9148b2d9ded958f99b9d49ea1576aefd27450149d53a98cf1ea07b4
                else
                  if c < 7 then
                    0x16cadd44fb6a2f1d7acb5ccbbe1ad5184daea61c99893ac261fccb3ea1e13176e22e421b30e08fded5c4169d92e35459ac1728edc54c7b6d3471813307c7b56f517708b048985bd2eaabcd92f789bc990881b1975906c434139de15b878cce92b9d6527c25a2c6b4bb064b35987e5060144467764460ceea12c04bc11217be23c14b7cad0f6b148039523dc864c2200bb4e162b8b30ef0ce5270b5aacada102c68c07ec972402177df24dbe011e9dcfcaa7f2dd04721a4b3b884e4a2578879a46c7629d42ad8c6c468cae2748bb15e5407cf7d51b386b835ceb85da4a31998ad27095e60c00822014a4cb89d07886f1cb545f2c9f0d1ea5e7aa29c91017c35cc9d8b2d5a925ce5c1
                  else
                    if c < 8 then
                      0xcc54ba2e7ef7dc3cf3143191d60834ca1ad2619dba6c24250b8e25620852b43a216060d75c1565d1492cb8ec414872244541765b0cb7903a18b6bbed2d9e1b1e283c476491898019f2e7b6de679989265eaa4a8650f11a7e636c7cdb7918144425bc11d256a4414e10bfa4daac28e4d0091c1e2262abccedc04cae685c12578938ef4828106db7e11738637a2c77b7edc8f415b96c23a1a264e106a6609dc4de221f4dd8a9c70bd3471cba23a249a3a5f72b7ef41ca7d02714b006f8420e7e346d4ac18a11f5446f3a31530977743b7d738e32a0f2c536f2ef430b434bc2434ef5da0a7a10b875d6ea05cd7856018774c01505b05b792eb35cd77a617908ad8ee6e9f2734b21bcf6
                    else
                      0xcbc8a701449414aafcc51a9ce1741fcb4624deda176d4a2bc25eb571d6699528a87d756f683cc439e2aaec0a8f0c2941108c64e64578ee5bf9ce56e820458df1f7de1f432a322ac36e53f4bb4bed8e7d99a6626b699ec26799555b1af41b01dbc0dbfb185ccabdd3cd134a7399a3b66db727d1b93c519dca1900b7710e812892f72c1914dfbe9372e94d9cace4c165255a0c9f54a2cb4e3139c6bb845113ccd5ae4f0792f819db0b115a54a1f9d8eccb0e07596404d50d09b9a7950b49c1dd09686e7aa89849bcfae04661fa6a4bb16cf073662f37e01b3c87b1c81ad246a5d4ac8892c038b1016fc822cbad876fcdc44e216e0509dca2e74d9d65c6d2cd23267de984ca6ad1421e
          else
            if b < 3 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x776f22ccc7d132f6c55f7691649471c540aaa82e60a698fb48ba4281cd764cb2b8b8e92cb4e8b3631b56926dc4e9e9914927198e0f04aa7a96bb52369531a1713159ca0963e39c70484006de33c6af11b96d25b1a714d443a671d2cd18a09a00582a71de0d5767521d5660dbcef5c03513e139cd943d2214424610c9ee6e243e8841a8aa60c99d4dc8103889461bccd5d9d8b666fca787ae09d9495a9acbedaa1d52ecb1025d5a3563ccfbae73354f1dc716bd2691c4cf95eb7820a5bc0c12a789d456f3cc468b9ab956745391da5a8aabab23294ae6ada46e471e474a9ad05874eba0fb1c7f1a1993c494cdda190798d1a042e46ac5a3c9d272ce655f4cbcd47bf2c2d66456ee80
                  else
                    0x822639e558ae4cf16fe60dad1d08e305769703536c8f1a6e566b80cf710e4bcd5fb102e5450998ad1e7c6e758ad04e8315582120a4c270c9c9712cf535193660829b1e6d777b889852d324705c60a747ec87bc5a2962733b9994c498edab06daccaf2c752e789030f09afb66c97373d83a1e441d8a5840900626952a87e26b7f020b420d739363cd3ccd7d94a96c5efc1c0da37afef67cfadfd55065a87afb4580a4197bc0f11428c6a7cade0c8f9ea5edae94ce68e90a7437fbccd5017c2766171a70b931e7b8bdac6b9630990ece7199eadce2af1f5b0fb8c2c83016fbbae6a1092e5207ad647d13d353a7194981b4e1848b9b9b202b71c1e85ce9a9c26cc562307518e12df19b
                else
                  if c < 3 then
                    0x145d320f2ab5048190e2d5a95d857cde9bb9d8cba770ec30cf0f31747cbcdad89e41a825e6775d35115e36ee670988d279d6bbf1c060f10509046cba3c2e88790e7ce57bc8935ab085f18d2fb4e4d9d66d1efc45a0b508a218e741469b0f4bcd582adb40f407f2869997175dd7760159d9f1662cf76383e10a815947c511548c665374dce426b608d44ae8185c59a15d7b248f3ef6ce8b4f268b14e2a682eabb312e6fcda61487093a4845aa76dd057cf250fd29d5832d4c1f135e806cc212a5865a5d86888accb237ee76ba7e3ae85e266ae24d2e7f3581b786a37ec8883a04a40e7b17b5edd70536a8eb7c43f0430ccca725a1179adc57c58bb4631ee699e496640b7c450bb64a
                  else
                    0xb83446913d83313e9b08f9fb729118c8f55f0fc7cb47117276607792007a6837d16844ecb498f8ce4dd20013d1242a997de25905fcee0017d26d0962e79b336e4b2e52cd0e1c462e439294a05d3a9b066da935aa85bc3239f3a11904348f31894f70a522adf8df5c4ab17479472a4a5ef974419423085a051fb6399e82bb014a9622daa959b2d7447459545d5926dcf6c8806fb7c3a6547881670cb433578625d521bb8e0c7489b0e62e9b4d11675f1e0101caa5e0995e8323ebeed0d074c5c7219d30941d4ea6fc33547bb4e4c9129ec268677cc0e479c55cb862c0f348ec93526c5cc0eb279ec05cbb618e123f0716119044d7a6cd3072847adbf4875390e462e3a2f3c3e5f29a
              else
                if c < 6 then
                  if c < 5 then
                    0x717b98e1bddf6007e946b2ddd0e1afb47144c98433bcdaed0f24a30894c84f8734903169916105cc42dd96b8a64d90b5114c6bc5d58f4e49a729bcf90a0810c3bdd179b122367cd0a0672b3b3ea9c04ac8b9a16b3d56de67699c2d6df9139453ea5aee0f0c5a2499f522d7cd280b14325db63478c2b0aa196180204a28b3b914464c2615a2414a34e08ebd0eb88f9b0aecb3d7cc1310cd4150ea52fbf0ee7ae70a4de082091ad50ec44522cd14e70f13c22530d55c7dcdf266027670dd4a302b4bb1ac44a53c54616bc3598419864bb9d909ac9a981e87eb00c3b4cda28c813e626e931c508aa1ee9d373e20d59c9a49e138a2e9f33b2b53a89240eb1ec9364a93635e3bf69b1a90
                  else
                    0x411436b00e66287bf869d2f10c155f6dccd6d03d47ce43a45f8b025d92c52b98619adef094a8aa0aee0026e82a0c63363b5af6a17eafb10e24c8150d4c1a28255ea555b1c7124163c07cda21c4eed3424886092dd70c97d5de88ebc82d9f5de73f79ae82c863301182ec28832c34acaaed9410ce07689027b80271ba57ef9f55ce1d2b2a23c26679dbede1518e544ecf81137233b2efc5e8ae337e89d8511fc19632df88a6a3cf293ed475409d4e89ede87142d61047c1d87e62d666dba2a14adc17452baec3ad6a2be832b8d5caae4215eb7399326ee64e6150a93d0b775b70740d243a521a4f6b53acd0b2314c99f95383ce4df97a88753775f06882eab20728823221e4a3b5d9
                else
                  if c < 7 then
                    0xcf5bfbba838542bdc91c29afbba59970373379d2a6a21ee12a2ed5863e5f3aea52dd662920c72c377d83f1ed18b3a363d81e9b1054142ae6eada1a898c7452ed8cec3c96c288ad34a6445a80c4fa725a1849c19f22474c2afb6ad7b4c9676acd9e4b17bd22460a2d21a55f06c5836e233245e30005cfb218f38a330815c2449d86950adf7dd04370ea3128768d0e39ced172986239c95fa2a656065b67442d695ad0b56c1a5caa22bcce0c06d385585848781d7374dc0ed509d856773aed0629a4e6c73eea8f367824117d8659f41a6a250677939e82aedac7c38e3e6e69d34a1193c2aca055cb9880955b66310da82ac67b371cc80163896303c17424f00629455888722db8be44
                  else
                    0xb690173ca29b0fc00c539242e39498574a43f0042921917866ac9cd0f6b5348c94daf028b9e1c5c50992d362f03a1f026cea88db19b30cf65648a0b4c6be106003639779305cc61ab8adc2c5d6ae09605cb2b2f3369a8289f7cdf3399e727ccb8d2de82322c8bc9eb9936f057b40092e0b79758f20968610552ed059378ee56bcdc4235521b58ed34140237a76a6d52553b5c3107e815b47909532b56af9a47d7369f2aba4a6ab9462b18c4f91bb2cba0a04b95c2d47132ecc5742ab1ef01e03c45aad5a4d13bb7455148c6f35ae3924c684140e61a9a7376dd619ecd7717fcd1056bc3b7aa73a41e63cee4db1da9e12d1379a02d3a25c845fd6a98c9953504eda03b9f9059480bb
            else
              if b < 4 then
                if c < 3 then
                  if c < 1 then
                    0xc25b023817b4691d4a00859424780bd4a00410ada6be848d39eb010da074264a1948b8c554f27a7380630ed8f41c55020de602e71572b697e8b9204e13531ba8ec91607d85b154213fcc802aec0d6a1c2dcdae8c20ade84f249d15a1265097c67a3eb30c7e6e0058f102b2a146f788d8b82d36e98a2b00304d038e666a599831ecf30089af08af5720fc167a51950ecbc4f34c6091a4158ca12a34ed1955f41cdc048a549fa92c43211caf5d6d1193a8133663b1c268d27a5510c07c420f70d3bafce7a2e73497b75d5b5153aca1583eddb1a59f1f08de72ee188d7f5be02e6529e12b05a1990aca82f27b7d88394a8ed6a0266cea07e8683256737871ebf5a4394c339b72a9187c
                  else
                    if c < 2 then
                      0x4377ef13bab6d3800b0b8390167e9369750f7590e234a9cc4d7e1857b850aad5b699f091b831e71a5670ccfbe079d5908f8ba1cd8892b48ddc4354f4dab9aa44c149310e0900d41219f66f86fa8fc3565490219de666963c4d22f28de0832858ec5990c8c0d4e37c64ea996f32102088ac650c331083011658805cba321452749837b2c420031a0cc5cc3a1024eb4028ee812f0410c3c3506425285fd5e0e9e4cb3a105b8cba0e626317f394e5c3c43d23b932d35fbe28a64c91b533283cdb26b86b8a55a7fcc61ce554eef4877777b5a4aa988b6b99b6c3bfb956014bfc5d3601494e8b5396566d9ed6adcc74dce8e0c4b0c55c62fcd8f67c51dc2a7d08a59862a48ab7c1bf749f
                    else
                      0xdd248dae9233154b4709d36468772c603ecd2d14009c8673e317dea2fdcac6f49539576652c3857e13a25d82eba6fa06c0702b907545187205472d20b5fa5c69c31bc725a650a88d8e42f22dbf22de160d8b489dd7bc7b4085957f422ec619b07f26f922239b6f4875f0c07986dc6cb741a136d582cda793c9213aea9b02720a91c78392d5dcde813324ed61a661fd298cac00ed22665f3d7ced0b0d7d183324e624b1cb7ba5f67c4cd093797cb7334d44402999a041c5e5bbf630d2844fa5a2d9485f6c656cec2ea49561178c02e687591c2cc6d1832d4be53230c2559e6095e96b6dc0b1991da00d54841063b3708dbb208d53245b6ac5c858ec180d7457abb742724bd2f15742
                else
                  if c < 5 then
                    if c < 4 then
                      0x308ea69b3b1492224a20119e59d15790ef28cc95711d166ab69c621b870c6304ccacc44ccfc58b81ea5bcdbe17a9da90d0a0356b22de5cfa884a102fac9081dd8a84760c24aa73d7f2e8b0c4d460dfcd466e2e5668c87c01f284ebbec109271d9222e7d234e9c6847b04b05a22ed31deb7acdef5e47a0b37b6559660207614174e448cad1d0a2e5f110f1b98225a69eee0344f675d18d8939fae7859402a9274ad37db4dee82e6cd7d03804de5b1a2bca54f9628353e986f2220c552ac67b3e82d8386a0e1ade5df02e87bae2f1e0e59156e5ad30a3f49967a7518e6cb293d626c522d8200f7a11c5378361af19000b891b7d57178d4d67041b66818710da601921a4e5a9f0ad9b8
                    else
                      0xddbaf59d27c10da39529641de51ade8447407504b37e4a99741c8f551ee10ca0b239f35b0192c7d4d0d869f5c5b02d0cb0cbaadbb71d7fc96feaa4bb5e2b0fe039c0d4b4412f674d368ae121985d3bcdc84c772d5f07af2df19c5606adcb396fe522418f390edd22a0563833437407cd509d45e94524191249eb0235d3f491e48991762fc60038262e5d4691f1157ee6973c4e4011ecc785487694ccaebc379f4cf8d2956b88c4e6e1242b87127b24d80f4e3aed6cbae888d5ca694f1d4eb42cef1a5e74039c8816d804a7f7b191096f669f204d70bef00a20f53908955f62dddb093ce63960986ab42fe661fb8d8e258a378fe0530bc2f2de4a65a6ddd1c9533b118996f40149db
                  else
                    if c < 6 then
                      0xbdb31c955c49c0bbd7acf442d674f681f8fa0d6ddfae078513c994c0dc607c61dcc3cac1ac525717171442fbcdf0a320a8bade4d8605337cd895e514ce540a8993b55d95196148518643df96c2f9c6048a938ba9c66678e4425524261e8ee113391ae0e8b3582a4c9280a833468e93ceb42c53302e24093504d7227b2c90f316d5c3a84d8e08d21c901c955eec08f5231bccb5e78c25f2dd44302bee26e2051d8220e178602850df10326ac9dde43faa2bee7ea17064c171dbf5bdc5e418f054883eb65c23086c51bbb5f792672a6611162a85cf2d428792a260544fb93cf1f04b1808a371b4cb9b847c3c7512d654f85c84f173061be8c4bbb91e2e849230937ce2b9686aa86f34
                    else
                      0x4da493279d0d7de886868f16b454604585a4ca081ec497a4d7aeb9d55eadc4893b5735b40b50f7c91b82b412db039393384a0db7ac53df2de219f72c95b2caca0a6f3f6c8b7270a02c169130d99317b6ab8676ca18a2ce851b1426c400a9443032be469879e8538d00d6730bb19f3302e5567cd411249d7c2b214b1e0d412d823194129c0f71da7d09a017ccab841dd0a39c882d65b912fc88802ef548af3536cad8ea8ce1508a6d035a323e19402f6d8856c9b48621b41adb01686bf2ea84979c0e5eaeba961a9eaac2c6a556d9adce9eb3092b05eedc4c2aecc9449c2d27076834eb8d9b9cec51fcdc3485cc36767b8e1495087276871c651e760aa5c40669bec468f9b9450b6e
              else
                if c < 3 then
                  if c < 1 then
                    0x548d78a121e62030ecceb9cbd63522b61a4fdca4eb57844f25d5b501b84a3ad95b043943576a2ab2b5a826fc09a0e0c3e89273d0e01dbc1cb9e92f028592b60a981f83ac3ba571f1dce440a045c7c4a124c42e215705e5454015a9b8b9c0972e97a560da1930c105538704da61c0442820f37b4dc253ba9ce7ae21385a65d01a59265d381afc3546fdc4e796f0a0a6b4975a26477b379108a639e2e8b2658d52e65245e04a09386eaaed08b893b9081af26b2e3ae54b3a59ca610f28caed4909e78689b3a61ae86e5eed4721472dc00c07f88cc35426569cde298d3cac4f26a6464cabd261584a914097db2d4c0163add891dfe6287986a4e66acf2da3809d856a64d6eeead2de9a
                  else
                    if c < 2 then
                      0x65f2ac4a989cac15a70d7d07ce6ac0b3212d2aa80cb0090aded66a42eab2db896321f7525d55136871b711c9c4d24be4367a4d8183ef43cd3b6cb90a0ed3d5747300b9fa528edb66f333b798dc480cb4749e30dd9b3013c5ac92159ab6e92d25a512c3dac11a1851ca2821092f295c23a8f201d94a46af050c3b8fc2a993e92e8cc9dcb4baf17a71412ee2d3f674997940d2819afadb5e85e9bde181a25bc28c262000f071bc96a4e573d0330d05a1617c705562988a1db99af76a0480b07b11a7c1563a72e5a718dba264247d9b24c638e0adfa6d227a56e26e8cc7aa45303c5a3b34d1773c1c3bc3c8e8f698ce905e59232df04ec73448dd927a2d9236195bc7cedd29c467a71e
                    else
                      0xe912ec9abd4032020e929034b5f9cea2a4ec36a22fbd21a4f10c0a6d09c1024194c1e0c9381a720f771e066e4b06a77bde891b86ad53f01c8da646b93d4ba881ee5a32a0fcc6fb37d9ce897f9102dcf3297dba4a809b33acf93ad060ae90c34e8b2eefbc8068ba4b0262a34d9a567094f292ec41281133927a6210a62b0a5171f0a9e5867531745e2613948b369de49141d222b4c994db41df7b9150983095db1b0f70af3c6721eb25ee0e766d3844b051695049b3c272f26dd5ce5dd5851110d4cb05766f3bba0ec789c235f0fe20f09b0e12a12ac6ce8ec4c96488c8c44b6ac530172a8d939a59b75ba355e64bbe9ba0bbc73e2d8999d8c3939ea28b5d4831b71577514ba09c6d
                else
                  if c < 4 then
                    0x523d1484a1334d9eeadd6a613deda93d58ede73594e462644c9eb37f02540103397c789f95e5f80ee3318b88541e6d46eb86ac821e130936d4d1ea908270ee026ee22b35a2927d22457b5cb4737274fb6f264376b770015b989a6ef39cc5b266231805094898703219b47588645b56030a15cad20ae482b253879c3efd218ee46466c8dc04bb1e8efe52795aa1949a2bcef2acbb2332e503d00f5b0ad58462577e15666b4d52414b8886783a4210323523163a208a6e485899881a098e0d4dcb9e0678b9cd8c7a0d63b2608f64e06191763c873659438bcb673558cdf1e2507afcc50ee5a54ead362a0da447343501d2288c877c8ad424da9b0e06bb2ec501e0549373c40bdae2f2
                  else
                    if c < 5 then
                      0x8cd0fa269e67dc329f257b883b4171a2eb0dc573a20867b2dcd0681530abeddee9535c723428afca4a1bcf28c74971027ad301344af1baa61414c5fa3fce674ddc4a5eeee8df75c5cb5b4f905b19d2ed8a46b4ae95a9d79df8420e5b33ddd8f62f69156d9bb08b17a9a5e043045ccc14ec6627c79071d60241ea2f041ada3183224c83357313b6a61905c6e1cb21cd96b300d401292ec3a16be168d2e099912e5e295f26de82170cf2da2e6a23e5f18cdb10fc527c948dd6f4c194d14288dc999f7973c6aa63716f07012a21e0163539126fefcaf0e264b6daf822f24ab0b01439037511e95a425f5cb3db68a481db58a9e5d97af4665f822555d38e505b1c260b36e10ba6561317
                    else
                      0xce4eae2553ed04abe2e40a233cbf26869b62869c8ed34c899742e152481bed17aa2412b956e2ae0dede5b219f3b2f2b2b57b9a39c8232a0737a8ad1393902e52c00ef2c6cbf29e906b05724de5e2c99d34cf045bb71dc59949cc25caaf4627d1250a83c16a5f7f3ac98498df657dfab64d6d60a1c5f0c5449969527e1e6859bacd6b2a11c1f6e384fa88cba49caf7ca60d0b57f27cee5b6d91c6f1e2acf636e198c655f372cca7d255a8102261fbccace23c3d6d15beb9399d6e015a4444b593a5f80f425acec8eaaa345b46832ddbc289a2c99d0cc99792e9013b7efec59f7b1702e5635344b26c55c4b5503c05e3b89c8ac161ecaac21dba2c4c96b8b8ab75b6223c9620581ad0
        else
          if b < 7 then
            if b < 6 then
              if c < 2 then
                if c < 1 then
                  0x52b48271db5a225576baa17ab7c119c4a3b458a89a6cc1cfe9149aea57da2f404e76e103c7539f8d7bd6772391b10926804a8b680ba127acd9eac6e9a2cddbd042aeb324d450b80a31ad6776a3b832431eb5e69f9012ab1adb62af535116aa0b999f368af168d079c6afcb89976d9277b1d00714bb48b96cca176130fcaeb1576a01ea94074bc43d5defdf309d1a3c1c70da74b04e09568f1db74228d999e4b812ccdf496d6eb68ee88138b80412b0bdf20d4a33825501f14be7579934811626125de1201a2fdb48e7480cd2f1ecddb850b583c375554d70425653cf124dca5dc54265f42b46eaed94b811a865e4132b493e1ad95b91adcdc8a8cd512b29e1649bc56f287b31218e
                else
                  0x987602e659b707f241d6acc92b19e7824811ca764e62a475b2cd71c7172332d716e42486699dbfc4aa3af4ca72ac2391e7e3900423bb5d74d8dc8d55c59d24478522928bd4b0fce6d62178ab349a16a1426790df18460c252b4b3c2fd833dbce64620fbb56d143f7419767c4612f149dae4690642c9c059b15150c550819c9f551b07107838e596becc086f29868174da2ec2e84b4af75bb321ae84d80469f8207e36ea925d83606c4a27278752e028995b5e10b031eab781ed707bad09b816a0129c1390d8b5173281c67c958ab3529654938df66e08659a6232971acc8d4d54d1242a7b39226358fc918ebda1a89c8ece437046d5d352d2b499236a306e8e956817b08d8824e
              else
                if c < 3 then
                  0x7b3dc71f2a74b4f93cf1bd3b92827912fbd1101434a350e712bbcf61e44a67c151ade14e3928c711c1c68c7be9da1676298a66319de19aeb937985dac90343b83afbc750621280eba36759869cc30dd3ebeac41b128c6092d91000545cc302947835210bc47ab8f100bab7221e222b899015178c108321b08756f6921e487a055c09f3922db68dc66d0bf37da4009635472091754972c0bb5380695f31f80ff06c9f70d28320a121d0e61d70a8195b6c1b019befc4c1f3def311305118c24ea271420a9b6bd624260e8702705387d761ec056b295ac9f6047ea61ea9f590df304b777efb3af9d80260de6436d0c0b249b325f78abdaaaabc6b30545ebdfd6f0ad3c581cec7839411
                else
                  if c < 4 then
                    0xb0595ec8a831e23b96ac849b566dca3b576492709ed9e27368a151e28cb17d975cc8a015a57ee1cdfcbb5f951886dcf96147334233ac85c53cd0a66e737459a059493bbc616600a12873f0df981120c8a76344f7e739b35cb78f1841ba8edcd8a94c195d1b6eda7b477a37821cb4775449144e355a369aeb5b92550d3d4bb1b4974758fcd07c74645e6324d4105cf1b205d82481f6cf3dfd227ad92bc23dab4fa4408fa379cae42b21f5115427e2e8a35b93b51793a8442e3ec3e9556000289428b00b32f8ce34b62a75c7d83740ad5023ede6f27819acc5d029021ae25144d856bcde2214ad98a4766033a7e20d2d5d24c49db8da898cf1bc50d42329001a5b0c288905371976ca
                  else
                    0x2a2bb80ab4b459e0401d70234fe876875f93da40cb2dc5618f7384ef28fd5c7e468e29bd09056aadeea1d09c03b112de8a033ce5ab15cdeab2f67895452cd8144adbb1be848d11a49ed554b742925e02333510fdd167a6fc66b45a075240b861424859ef7e67c4215a745303a08ed84a4ecdb31cc6cdbd7f195173c0693e8deae11ad076176913e9943dbccee21c8fb4b50f30e013cd03c257fceb1b0ca601c1b266935cb8d1e93d742dedd6c692e40f392cb73b8472cce9692cbb78e6c0bfbd7a32e258a60ab8c1ff077640e0e9c68a0edcf6e40db341908d7fca80e710a4dceb2bdf0f24ce73d6d5cdefe0f4dfe276a7159dc19cc0a98ada3c10cd3a2a160c33af2a11e62c778
            else
              if c < 2 then
                if c < 1 then
                  0x6443b7aa70006e91c4964bf0193e8919dde3a5c4932030b6100232aaa4d14065424dac446d6be2a9346d6de4b1cd086a4dc8d6433b8e152f1eb93bc9ae0c38b51f24ed438e6903bc96f444e1857ce648a992ac2ddf7136a2655854132190e3609864208746e4566d70a2752b132ee82585bb8746495932f73407ca9a000d38fd8ba2a2803f4c1f363979ab53e12f64e7cdee20f0a38ead1eb461c15d5fb76cb6bd64838d8feb4ca7a6dbbb5a54150498320b2e33e5892d59cf275a7703110e357e445870b49edc9edc9d900bf0af2c9e136f2f7e791d7cb9d613933433edf222b0c0b69a4e850a440303951537a4a70954fbab2f2c1432484279a169ab329ed87a7aecf316048011
                else
                  0x1b43ed35161d51dad53363a7eb11206314e092c8132b4e92c8c88014c6034a999f48b96adc837c54b51f7cd63173ae5ad2686f013b8ed04b6232d227649181db1bf122fea4d703933fa2acad7314543c8e1f5702e8fd62c549b00e8da71df1ce20e42f953e2a7ba79e344d0e258cd8cd916ff06b505ea81e970710c2b89f9882b33bcc69f3638f3c3936b0cc391acf2b03ccae22241cde2b169cfae5e6763b204b8cd233a8177785846de4badb04c008922434984461bb296b2f874298dd8ea197955fb3377a461f151ec0c78c1e34599e644660cba42df52ca3bc167b5cd5cba4698d0fdedd5960b997650a7b8a32d522137716f21c5a4c68c1f2caa646142957c43a26e066c64b
              else
                if c < 3 then
                  0x7d896d1f86c29c03af3f7572c142921697bb9229255557e3760e67cde671b2134b46584fe10988c47c8c82249a9f5848c10760ee88b4a707f58cceb8bf01418635e8963e8f0afad47848dfee643b25412591204fa480efb9f50ebacdd578011a1949ce18923815b1c4392c1d9754304053b9593b887a40f89d9b479354eaf0bb888e11037c6ea5796d98256b0b120ea093916c0602914246523e125e40dcb990cc8271575a60e76927cede4ad789676c09e0a28a5a4073d9386d19ec09d1e3310a5b815d7660e7764ed27e26871a1711278cc6e49b0c3364ec0482ec4a0f7b34203a2a25eb3d45b942f588e80ab6b58abc5a2b2b1471326accf1c7cc55b2e354c18bdaa37aa1642b
                else
                  0xaea44882e4dd1cdd8379885777bd5115be1d09288ae01a268ad44388316a35a3c968437b96f0d4cd088be1cc142da19f56ac35c2015e2834a397b048c43bb6c289ce70f4fb29670a6442a6db148b11380da866044eb394c5e363a32a65691aba9b6677d9c5cd03c80de5c47860289c29fb23102007ccfab16299037e69c14cb0896222fcd34ddcca864582fbe7e43d0fa2f0b3bfa126436e618b0b0cd2bc46a535ee4fb037ee3e741f5bb4519a2c398aadc12d2d94ce6bb85f24c9c0d3099bc9e75d44180e5289b78129c6aa7f3e062ccb747694965f104ea9e2a096bb78a2ddcdc8965abf50f786b12d1589c061ed20399787e1410e486bb19c3b1c1026d165a667755138d27b47
          else
            if b < 8 then
              if c < 1 then
                0xf362f65a180174acc8851be86fa54cbc810796271465010e00eecbb8a519381e297f2747b9cb1b8f6a698c5b540190ef0748fbed4c741a06e136a8112307976949967552c1d382850c2b032bae5580a8d830b91e52b2ddd50727b55910ced58ec9f6dc0aa71b89ce8e68e5864ee23231871667b3f19326a4e5815a44e409971334c8fd3a301e3618da5158333755e7e809c91079be8da849c08409ee379129c38aad7e7b5d91dafb2f6b9403cac9b66a993e47a3a1dbe4c5bea73865704e8d85047688a51f0beb645c19746503bcf88382c7c6a80000eca330b99be269e20df482db2c2662c5f71f6aedd588c42cb7e55d6c514ab10bc8edc9b25d49d2a584d90bd60c9b9f599179
              else
                if c < 2 then
                  0x35a4b28b06156061934b3abb71d9a1d4a61d0d31313f86629296c95311b1032c154921b0eb19ba1463b7be9d22530e85c2471f4c2c500075e64ee8ab87671feaec6f84eb17693107b4cb0f579f3a7976b7770f34252285a06cc310288486d7c539bb12269db1e422021f5c0814c15be33b48a70c5d8dc3dcc9210802ce2d934e5333a3741509e83dfcefa2ba78baca5ae39bea2c1e2e4b0ed665a273c1a7e36f98467a1db8a8f6780211bbb21c8c7d9955d0f8d586fc64932d01e905a55bcce6c014f4ede7b92de40541d998e9b230c9c29f13aba3a43de33f517a2b4931e1cad9bf8570968e2b126273c7a6e6bf3229ebb95dd06b58ab3b6c04e8d055bd6f11c806edbe6e62c0c6
                else
                  0x7d530593ac8c38d5e7685c1ed2fbb75f018e604cc88d9581ae341114090bb9eaa96d01251518525962cba79b74f07d84bd2df399b6579892ba375d82555c06956f00e8e809be5f2c691283eb13382e6af534218f85617619d355380c9c5f2afc71e52d447ebc6fa574466a248f2d1e5b37956a231ce6b85560e9ed7543f259c9e2c8c6c083a9ea1d514f5dc7016a46d4986dca6196b54a0564f20d2fe6f195d19072efb5b51ad7af18427b72a03c1f5ce49814c39084ae8493e8ed17377d552cb1608f5155063f489fc05efbe271c88f2edcbdc8d28a992d8e632b5cb037e6aa6225170e6e15922f1aac20f82140a8ef439e418344356430a3e46b757fbbd0b1a46905a49ea93c5c
            else
              if b < 9 then
                if c < 1 then
                  0xa6bba84723f4e30e47bb248e9e70b834a8cc57bbb368b0229e2c4b46c326b0235e5f39a10f96e7587568e18a0769b64b40f941def15819d346e50c86075bcb7d18ec42e6d63e965b5a1ecda2ca2c608353d66174922b8a00baec718dda2546aceab5421f162de68f039d466c1a9a09b3377017b46424ad8e6b48012f1e11492f2b17b2d2f2c657e305c59f929f083a2a6c296f540dfcce29127607cb8b947ab70c702b1afbe4116dd323e60892f1e1fd39c13282bf6116ac65f5b75e9f4689375a6a1c641e2b52a0a665520e6aee831b2820ea55b9985b34a5c50b92418b3d15853306e930652de9dc83473a8200a0e35c4d620480cc8f79558b7de174500fb7a86a7f430b3938ee
                else
                  0x9d08705522b366a3b09c0a91dd458b69cadc97c8dad1be5fa2fadfd352b1627b923f77217121e961368f83c5f86c45354b5798c868eadc1a35cfbdf038b6a18a349da16ba6ceb7ef881ef6b872dc38acc8cfcd4d524cc14d2e5cf03c73ac2acc71fe9f12d8dbb7731538f7e008e22fb1ef120f4530a8a41fba8762e56db2ccdb0752bbdb67b20983284c31cd6f3ce5aba4c05524bc059998ec9a794f5a8d52423b19a31400062e5210122faf93230eac1ad4307b297d1441e4a0617ad5435496094d911276b9efba4e83c22d0597028a1610bcd31d8eaa5f00bcf5d189d3dd2af2dd7b511b5a574a14303eba8ab19d8602cc9648a20388c81ef22a443aa0ecefb7facba45517a820
              else
                0x1aceb598ddeddde1c476f5141d5a3021f2fbdd1d6b3086f90c3ac1e333f15b264af0dc56c7439eb282732a328994e0f0e9db74871422a9d9ac509d8b0a14cd887da9e52f341df4c5556cb800893666ef22d66b29f36ba32bced848edb4f1cdaca896ccb408d68e90350fc17aaca39d54748442274443897bcc64c2eed176a9e79c1c0366b4819797a53ac565e8c5a30385511b16cbacac7cbbf1ad34606df1cc30c60a39c785f039585e2fd0fbc977035cb930d86fbaa7ede2e26438f5920a5b68585969c1aa1e750553b0f2dc11a89427a088a28bd4bca87d112309aea039c8c7b66e1e557a3c4403eed6becd0c9ec0d00eddbc0d5f9a4a0d6af5f7793cd60f76cf9cc3ba10ea4b
      else
        if a < 17 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x6d17c9e434b915aae37894326b1161302ab7b706e21f79b42c235a35f42a4d57c7c285f650aa020599e07506997d83a1cc978cb20cecbb6863159760dc6409e8c4f91f5609f296fb0048b71f8526641dc76193e6ce740dd5a6105e62684b96e09b4bab566846bc9098bb30ab32aad74c436c82e7134ebf33729396d84126d9bb67ed1e998bb1f22240145449ee94a9885fb1a00230799920741123b361975746d493e1a1623c5b384c6b847f61f971491ae6231b30131d6f429b0e2394b1f2ba061a6f652e687b8ee538658ddc1bce31ad009873c8b83752c952512109832409c00dfe35b3245bc8e17b6a83e179da6b6560d0558bd6e8edaa83311e82a507dfb5bc1b51d2e07672
                    else
                      0x6559e307bce42d8416be510a6e48f00dcd1cef60065b41927b2a21d7235587bd307cfe707abcfaab092c003b147867d699324e36fefa4767f0746d050c36e0d8356c4615227944ee3a77eb3c342351d069107b6f49b2648d3517c9c76808c81a7c0e8053be9e9b49fb36566988a1ee60059a9aa6e328c64d97866ceaaa8d1a541ee3836e54f3e737470b61429d4f072bade70bb29156a8d7d59545fc1438b938666b1ab478826356ecfa018e801c0969f5de706e4a6530556b7810d76a94b7f0308905b2405a61d154e207cf9891b9a50b67ad97e4a8d70e98de1d0e89814f0c66b239e83041bb63275278ae1043906b52696942a08c4676c13e4c524559dce81ba6193a774a7910
                  else
                    if c < 3 then
                      0x186c4db2287ae9322b9554773aa23ae41404b82151c31dc275c799042b357b5c77059518903c3c92a65e3846533f8141c5cbb0164b9d651bebc65ed428eec0401093961ef59c76273182cbe6810669d05ad047abdfae62463160b00a8be6987a39479aed49db7d6c42afb44890a365c901b51b918339d97472c6476e28d0647b23d8ee6e32082d83a74ae632371287ef894c8b6abdd029b79d7d8233256c1d783b030d79b51da2ecd4d1610e86e14c846f8e26505f768d51d2ca36f4055710a181d0e33a8c33b0fec130569f7783a408e89c0fc12bd224ca73811054138b4e96fbbdac619e483095b1da3727173e9741e94d7bbf7d2cb371f9648f0d9429f3c2c4c0418de57c6549
                    else
                      0x9c206be688912d8b1921c081b8768fee045d31ddaccc4590b899741cad90c47114eaf34ecd3d85c9a7a9d6691c31fb8e084ba1ca9adadd5b7374589644c98cef0b004410d808f0f09719013056078a282918be241de554d836c3ecc15c88f55ecf66c49dfd8f05cb4771a42486a4135104423072874e25eba24456eea7f5b7a2763b643ceae27c193112244c33525e64b74ef1c2982ec5f380e2645c5519dae3942c2095ab49166482357c316ea4150742428718d5f6020b644a932199c9785a88d2b9ea1bbb29d77c0589b4a5fc4660e9993ac729defe585292b9321a75ccaa1cc3c7d078276864a0c876dc4e135164d88ae7c5b9163842c3adf7a802f16d9d559b6fbb0817ce33
                else
                  if c < 6 then
                    if c < 5 then
                      0x1c2b95ad451c932a93db9094b9c490c137c0da0cb468724970098a4db55f090101574060859361b43cc045e2e41aabd2c9b41f5926a2dcb8b2c9370d2d4e3360fc86c6ea9adeeba6c8447165d9ae9f57abdd90877422cf7af3f84fa35c86b6a1eb9cdfcf42563cab26b5bb4af21786421cb8cd3ec30c66f56ad99d428aee518e13c413835c6297e94e9a82829981957c05420a7aa57097983baeac2e0db8ce6693192f10987cee16bb35c751dc766181cf1da136641ccd6b6c110afcc9b2ba48b86b349c93e7197e8e013189c9b4d4497012c84c56514f051b6465da66e215b58c34e1711d5b5e00f4115e4a85cfc0afd70db66c44aa83c4baba3d24a57e2ec9062415b8d6d19082
                    else
                      0x167e88c5aa3bc8f88968a90f113327235745f0042db6fe0e8ac3681029a91a1d8284573a09c97c3f6f330d234a4fcd48470ef6d4dd226ae1e39c21650da2f99b49b8ce37577345d3ca42a362a095714cb35573c82722af9121e5e2495bc5dcda588a072a1943898eacb5726e4d486f4bcba858c3da203e55d4b1afeaa7a3061b058ec1ded6214675ce70b0252b583a6594e21ead0b28184b01e83b340b70244dd98f3c3c64c79e76d14c0dbdc7511410284048a2338d3c3b226362da2e68040c08e55b5934d57b59bb5f7ee5a358a341dd5ed859420b7d2053b8682115183af6653a81fbb5063c51b245326e4bb80368d179d5b7b414c93da4cada727b738fd8a89f5340d2204868
                  else
                    if c < 7 then
                      0x58f4a03e7dd7991302a83e9dd3c439ab6e9dd743773b160301ce0fc22277f14aa33248b33e8a00e4664e75dbde0d151c15ebe184266f18590fadbdb39c3640c600665e8ca4039a456b90acef56f42a9490da65d70cb124dac58355d26fd2bf12d00de8c14e787ae08546922fbd78b93ab0666aace52d8b1f9c3b116ed1941d9b87df17fa430d6295941b72eb757925abcc2d4788a9f0bc26ab35e8358e07fc0361e2bc155625146744a61116e047cc431d604a90b0995634cd9b5d1464075063e1bbcdb1aa555256124224ef853f3858f7939a65c0508c213aeb788823f1b85d9dbc4c1b745405897b3cdaa9f3b72be34907001d51e75bb6670fb3a486deeef0adec6164012cb4d3
                    else
                      if c < 8 then
                        0x359376791252df66fca976076ca09f4c103b0cfe9eae95937dc32c0066f81581ac6127395930b244831dc8a7d120e20f741e45b5d6544c5d8c48a9bc253ba98a5e21ea49f479c24922b936053ae0504907c98ad2911892e40283c0c5918473cf1e6930493ceb2d7ecabf2d6408728dbcfb3282251c5ece4138852fc01134395b4dea53569ad8f5005a7a1136231a7442e4b387c99c947d63cc135939d5fc81c24a715d2813e884cf28308f4f368a1409a01e9031acb04d417c330b88e357b96b8da1f944d0d0ec122e5a6934edcd9fc289d7048558d5fbd8bef3f05d6ee615d5f766483989a7ad577d04e1c30564d20954e7b65aaf038359e1b7bb19df5672856536b5785a7e1ace
                      else
                        0x8e212f827706d8d0694af2abd6aaa73cb5b9289e35530aa782078d49a2913515463800b792751f7e854f8c65c784364eaaa74540694d3668d58efe42c1b36194c5207e969e44898e76c6a2e91b5ee653039977240e2583ee7cf5de08d1295a844f19efde9a1f2f509f697dec34f70ff2d49ad80d51f05116b657ddc4c15d0d769b7c79570ca8b07a1533a1491aa5feaeda44eeb6b1a1a08c1567480577830fb685f3c733ec9d8d78c9850d95a7580c0d33194da8aaa57a187aa9b1b2d1e50c711fca152643798e12dfd5a80c106e99af51366283d09cb79a7a6951e910edd6c81b9b949e5e74c68f88e51146692de7977aed97befc9684c0a99c08378b6abc0746c3455d4f77c577
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x73a2b477841dc9d7e1686363beb95cf10d8d50b5839f6544c1ea4ed7324a5ebee45da401e4e5a1ce90c8f303dec0bd64f0bc8a7220d15eaa6f87b10bdd63c661e116995f1c9ad5c0b0e64d3ed4e84f29f1bdef166df2462a77934a61e3d40e28c8890f3ac4c0f1995218ee468d681ab9cae619670d8f1675858c28ae2ca279435cb0373521abc08d7b0bef23547962693d2e4829e0cd41fed0109c7239a040457d5b339a5ecd2cd66af5c8c1025b432883f317b33023fa08b79d5a7e5fae306b2d4d9d0b44c86b741b3fc3f72515b6f061354d4485f1909864038627b17172cbca8520a7710ecbda77776a4a0f403aa52cb4e066d8f464938d1552574742b54151c1772535cba61d
                    else
                      0xdb2b265a1a2f2048fb90d30089d5cee3b1e48c9552d987ed432685985dd695896ac0c99352b2585712e21f53377634e6612823a371da30b39703a9c8175015e576da177ad6282546ecd4bc9a7b0914252f6afe25b4a2839a4cdcb647d55e299c5c85784566812ec34d99768a2a478e96883024c818ce96314c8b73a4938c7cbc7ba2f9b4e4332ca4f589a8137c5560455a9ecdba6f33a9b0fbc2456b900d18ee819c22410f234198a9f1ec7007318f398cc03267c6fbf7251aea078f2078217790dd5ec17773409020986340944f259914b3e658c73d489839263b1293a58b98853446250292cfb49db4c42c2209e7d26973358c58a699b174a526e4a97119747412e9fa06a2684c
                  else
                    if c < 3 then
                      0x159accab8122623a2749829f69eea16650cc967911c149813ec66c1fc6f698120e1166d454ee63d1d1449c4898e0308a7a2406dba882ca99ca64504202ceeab7cef95a91001db29aa2892e48102cc141011d8ef43a46198e2809cfac9ff1aac01f2b6ea4ff03829b1099710ec269380860e0de9a4a2684cfeded537ec2e8815b6777834c423c491ba22b4c4a18a6b7d241aa075db6232899532deae7ee4760bdae3286a0747ab357c92dd1b01a1405f6c8e3aba1a5469137772a050bb40886c77151e33b27bcdcd3285cede5950c4d8f5474b18d6aece9e9e5288dc7b83b57008f5ed2505d0491e22bb952619ce6130b399781d3c030ea40378f08926726f4ad40ba7301b27d89a7
                    else
                      0x6b75a5d93ad6d743f134159a14b3a77af89696d40c0e36ce6a8dec7144611899c5b57e9d059b3a7c2ded029dd679416ad00085d42e354e17cd6fba9451edaa470296715ae228aadf473205f1c69ca32904c9fbb2079da98430201488d490481b24340741cba5a0dd5a2933d26dc0428b4c30661c6dd8f5f6094cf4e6bcf8c8ddc097c970526cec2e3201aea18dbcfcd4923be70c8e2519ba9b7cb80836e4b9743c77af6ad7613b862a5293133224682d86d8fdc016a576b915b52ae99c995ce77a1986280deb71992eadd58b9915fa7ddbdc8c538073244b2f44713afc9001e2a2b86bb39b411b21154701e121822c104553b77490d438530e9c9632669b623a55c27710f765c333
                else
                  if c < 6 then
                    if c < 5 then
                      0x188686d47e0cddf789ddca9218c24e96c1c8d8061c5736c3944d488193920b11ce4031c85dbcccd91c9e1a72329734bc0e8a87e95a08a9f1acbae457b0589b65fde3f14460664868cd04926f55e99dec549ec16c90eea5208ab365c048944e9be86ab8ab86d90c265456206036b5f7d2290c5f60ec6c2994093aea10dc659c9e1c508e84d911e5e04c81a6a7a0ecb3b6214b97dab43ca675ede7b209007e807c755aa06c453051845e9adc0f4b1f78bc9f8472a91819281d631c9dd4f925d2f54b47c1b2c33072b2cc987cdf5263f740c20e0368dc7731e63a1400194662edb1bac4b76dbe01e2b613d5ee09c734e8aa993ed29503073b7d705d02055bb0f3806d9c69b6b8e20f1e
                    else
                      0x22f8792c9df3507a17207f2f8ea32ab8f304194bef68b6d7249b96d2cef81528b57358afe681651eec843ddd184d1b5857980f6cd230dcbba657232b2b6d276f95d9ee08eac09eaa17c6fac6af2b2754b6b80bc05ac0c048d8eba742af458aea1d39dc5a6047a041d88206e6933219b7ac7112c851348877e8a16fe65a7bebc7e832f304114b07ca16ab8c72998e86797d9430a83cf0703ee20561e5c410e06560c24955a613085b2a067a4d2210c4c3f6132dc53f49f3daa1a2cfb42bc88c5fb911fa1318b5b10c45b2eecfb460dc551ace0b51159ce53b4fc697c004ebc42a8369fe3b4f63e997844cba4edeb0f3a70562cb9dae0c12552acac7572d35798263ef7e6a78302d77
                  else
                    if c < 7 then
                      0x46634c1076b7098280be46d8e0eeae8cd28b05e1030641ad6ee0136eb1f8232693014aa804a19c393462eef75b12529a5ecf043045e20e85857aa7e5d89ea4afa629cb7c9f387e29bd647b12deb7380f0840e8a0c5e7dcb9c3726ce89e0dab1cd0178589602897662529157cbec61cde571358798e1b0a156b97bbc61b8f287094f354f44f166a167324803e78d85b4fc9f72e33c7a78ee511b0814c8c3a3c1ddc70bd87761660ae41973c6882502e684ea8dbe9794676c0f69cb41908c678a8696b2478c15508729a99d989305aabb7cf0ccb8a987734413caa437e432da163f469fdb65676c83dd063e7719d9ed6f03cf9429479ac4348caadfc15c971231a543b4eb5af42e290
                    else
                      0x4461f92b1318d40c4645f878d72a6b4966b78f7da21e9aa0df05b8bb02b0ac7411a0304c9b5457ac3ea2388564df28276896cf0f243a3ddb9a16b17c1c3ee2948029331029ed26076f22e424a98f8db2735afab34e72cd5f2e192cf3b0099aefe58d59afc992866959c6589649b4e1a33930220084527aa4d38dce2214f5cd07c1a468e5b68dd500b2837b9d8711eadf2504444d1e6060839d491df13bb57c2184576b32e497a9deb9d567c8adb7060c2eeec6f4e5dbe0c1f4485d6cadf2221b9684cecac5350b8ae022607776511091bdc68d794522fad25826ec1cee11ac5608ca3d412c347231acb5da709fc187808c95a1bb5370abc120e16d152f864bba5d9b88c4afeeee55
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x1967b38eae9cda65184536bd63cd6f024d37c14fa241cb4aa481d6fc500b203f4bcb256a72e33c4931d782a40b5dd41c773a1d274ad1128d638072268e0df15f910ef8d7464961c555b21c30d2185230fadb4f7e98bb9c63a438938fbee63389593357facccac8df363b6c1ebbdd8cb9f305df3900f3e12e8f6573e32207aacad5e39e922ced69561137e1c658123d95e9437ccf10c51eadc3c74f475c9c719a59d1a8df1d2c4055238b454966e6e9b3772a2c7b0289cc8583b179a54084720a5d7a413950419a8f68bb3590a124d01b6eab1e4f2b5f718f178704de943308ea3d6720d65a9b8e138777aeb7c90990f7cc3f6362a33c828059e87900031f470f7992bca4fe5cd66
                  else
                    if c < 2 then
                      0xbcf0e386f8948967f94d06d814fe9d7fb5d764c950da5b8d45666ec200355dc24fbf855f5d091b0d61e972ca643c57642dbe26ba738c69cec43a192bc84279adeac301263bbcad1bb27d5c3fa76286906a4de9fcdec739b42d10c1ae34c1ab214725cd1f50719ce019394a857a4a59987dee75eea2e323122ba3b554619890671c7886cda4f1efba8156cd1e749b915cc6e2248c42e9182a06a2bdc71488d1be2ed1966b77c276c55bb10e42092472a8e56c1d1a29a48019b1ed8a34d69a708854fb64359273d9dd79bec10ba1fa99503aa5b5f4067838f512a73698e7ca0b99a772be6b1ebd3c9e35ef5eaa329b8b4fb7bc1085b6a1c1ed39e631a9bed570152097170d948514b9
                    else
                      0xa5a8e0cdd18a3a16f00e3a2b25c6b8ce6305b6692e7c57d7b5e4218e350aa5d2e81c6cbc175006e76343b5eac6c8def79ef59f65bc84e1d8b63e5e1b9f9d163ed7ea1187811d31c9ee9df65a16655bb9bc60b5cc0ee1e71c3e4b9ea72ca20264217926b4fe2ece6c6eeaba708362d4350d7ca2a7515853eedd7c737de6dd2e19c3af84a7ecdd8192551a04055bc43ae3385dd9308dfac6ca81ab9bc56406b8a061d816782679bc298d67f204d8c71c496dc2679f973b7a10ed7bf0e054df4bc73acaf93d61dca90a72cf457107222b649060629d331d8f24a31b12b088ed87a3f2bc4303aa8ad555baafc63d4d629e60ba114313bb435a0cc0f0f7e998954acac942bf89b23490a3
                else
                  if c < 5 then
                    if c < 4 then
                      0x7dfed7b73d1611a3379b23ce919ed75d5371253010206410015ca4174583ba790af0b2674298e8bc2c6d4f3b67ce028985f519d558610e4f237d01e6aa05eee652353af8b632c2e1c05bb4c186c65d4d58f2899767b5a72c462a73c8679e8e598e105250d5a2c5e946acf6c9d76e833865abbddb2faa038d6da37a84b8dd2b552fba22c1bf584b00beda6ef18164d64649353bd3b34025b15ac3513cca5242d182d8ce1ada3e56b661a9844e9a5017adf430bb9bd82e1a4d2cf82cc56a756bfc707871312733b409797dbedd4e9a70e8760cb8314bd9fdd8a9a0fa286aafbf90eca17c04c43077ef0370b523dc673bdf18d8c530a8101212538951ec4590d10d7d8f261a7cb6bde4
                    else
                      0x554d4d2eebd7d09a6443575796b1461acf1f1f4a97adca39ce0388c54564358ed61f361bb8466a35a7dd5a7e24b009206ec41c91e40f22c4f27c7d10603538098343ac7d4235b121e75a0f704650efa4de7a80619b7e305817263c8a1ce6ddcad184ca1591f353c50a9f3c04c548d8046ca9132ec1ac4667d27bb8e30098aaa78d46ad216e455d79c43651e3eeb0ce2cf19c053ce7dec17e9001ed5a31f7b6608694bfc271111d137a95d8cb925c221b467c0936a74abc9ed2b749a426449ae25462f3c24ba85f7834c44142cc6e7233860e452c59c8d5f2935385d2be6e610a133ef59e7666636251027fb3bcee45d08a0e894e1cb974b5bbbd26761d92ac04cd2444a74de7a5aa
                  else
                    if c < 6 then
                      0x6c8274580a5c3ca12a4047e44f2a5a4d2c40320977ed7c9f08758495aea7472655e4c13a7649574ad490d4ef14e0ae1a5979a5605ab9db638691716f66d669034456a8b3a467742a815739903049bd723310ac18a818b5d8daac6e55f3cd8098cc3ed8ab198a4eebde6852d88dba197314c48f4227f0b1a1423c1a98165b4e524fa0a79d1c1b3705b37128c50bdd0d0ab97d72a659f5235781247d63aac9a8959673b3beca4ba4039150142d08cd45b531d5ecea427eec59071c5d05bb8ac88aba11a739f7ed3f195bc03cf1b793c9c1bdf343615ddc63423863bbbc1f3215f0917afc412983a8436e8f4e83c751dcb0773672d176ae2d0406292cc49643920a08b195fcae707411
                    else
                      0x5f51f9cb664531c94ccba75d23a6b41225a9103271d59a529e5db3d0f3260a648f88806a36d9d2da01bb58e37bb6449ecf9de3237b0e74a16195d41fd76469a2697c200874a1874599fa8c9a14040a13f365b8b655fb35c0c2a7455aca816dd34e1e79ca76827e025146cb8eef08e50a2c182cad62e3ae1a648429a64bba814663a1cb11e1ee10921830c0e720355935e686191d1a146cd715698e00d875d9559962f0422f00e37ac30bf107c6c6b070e21d4db532ccb475eaae59f127be548c797dcb4da593e755cc5a2523c022193e1c65351c307aae4056ece2a4cd747458560c3d5525a00e758e6218dc246528fc0bc340a80a75a6ac0d790a7589863a724a1fe2cb5d60fdf0
              else
                if c < 3 then
                  if c < 1 then
                    0x7c98ed94b3f64b8f0044a0e6cf1d871834788b7d14df0c31a555e0c0ace91bc0937ba05be5d1e0da2d5ca970dd484a56e9ab4e1702239e48f1b5a31e9ec6a576a2d44f79fc152310c238813c5cfca6896d0e3401d14dcdebabb6ed68bb0eec2fc6758bc1e47772662dbd07783ad88a86ad718b611ab8f439d5508f6fa4d4b8e617f11d6d2c6ee1cdd94429f9eb9de2d35e7489da4e051eadb535c1b7976bceefcdd4caac1d94234fd53d68112d5ce850c227a22aee2e17eb2de028654988620d17ad679dd76cc97177548c24bafaa688475f92fe7b00b34130d29582e20411379e226e5d4cdd3cc19f101af370c545b681376e22413817a82902772408c8b13b930deb99ab327a43
                  else
                    if c < 2 then
                      0x9260ac9894d9e554ef07abe2ef9853c19ae2ee8ccfc35b8f68d7d18000ed99d2e1b35c494244ae46cdf4191569b2409505ab21dabb6d312ef388352698b435262b415f47591e61c52bb985cece77c8c6ba58b2e9ae2af8038682963652455dc092256f35d19b1f55100aa25237b0b5165691aa2609b1498356c4296ac6a5e1f872eb58bb06121e0f75228955279d0bba540ec5c14724a33d15ceebed288ea49302df7ef00d285d4cdb6e9d1e3e4234bdac69012052eee67e83551c3d842e9bdfe48f2e09bcc3e80ccc34c2c6a605529a73f98a9c615ac496e8b19c5f2cc092ad8f83463a1d78dfd776b5282f1b4579b1230793478d4cbab54ac33c6a6877f146f5c93d9e5eae93eb
                    else
                      0x17cee7e06b29442113557785b1e49e2c24e699e62d7d30ed4a591c100c0f41235d9374b0cf6c40c01b366a2511067652c69a91e0ecc3cb16303a68de8cbeddce0cb0162d35470708bbbd523e8e2c702f258f077a35915628ec7259178011409da0031b0805128899d9064d4134c27c30862feb8a53119d1f3ba95b01c25875ea0dc350abd819e2570ba18a3f210e929e0b6a6a72a87cdce10648161d15e1974c5cee4e17b44d94ac1965eb1a0614d77e394325cd9c9c5b46d20a944ba1f3352bf3a6c3f206b8d64a3654430783144babc7773abd223672c15d2a97e4a5ba27420e8e2160989de74c3e14321e788815b83769c9000ad960237aa81611bee9545da68776c4e4181c66
                else
                  if c < 4 then
                    0xb6cdd180cbfaacf3e87da9774efae94f3d60b325e3f1daf9ec1726ad9c3a041354f0f4a4ae8d6f53a18fe8ce109ecba6be605cd0d091be995064a89f942a099723037935288408ec3f435001850db0e22d4cdc0abd4c4b345255405bf309f45050a7fa6406f5da20f656cc6365e360d07af45e7c02d321adeb804106021bcf91dd5b38d349296c14107723374802c5dd3e7d02e25458bbc779573656669703e150a8f25ab6b8653725def641ae24539b66413ac436e3bb120eba3d6d4ea800e6b2f7e8bd660b150d82cc9d7bdfb8dbb725c3b34050395eb8c4d6e2c223257a1829d46af65bb16dbdecc0c84911a9595b480b939d4bb7acfbc99569c1884ccce843f404e942cb2917
                  else
                    if c < 5 then
                      0xdcb3f3a8c1e46aadca78217305d097c7791eb202141e7eb89ab0c18b610e891ea7f19212bd33c7d17d7a80292c74a5f7a913caa62de826c760c57e6b8498ad6ec05688c7609b80dcba6d8a21cd9ea2420b9a79751f46503b9430c6b19cc5239b183cd940ec92dc5a6dcaf1c7342486d0dc915444684d936f0500de09e365ede8aa9f84ecc3127843099ed47ad5b993b9e88219ae344ac1296cb06749ede1939b1adfdd69bbbae225ddd69c8e4377d89ecb2705dee002efc247f18d569e1703f4393d799cf82653910dcc1173b2a278f31c6a57c0dc43c193744c24b13288eddc7154a01fea38d25182df914c9208fc1736df0ca0c7b68b6cefb7acb1e19918d3238050fbb33e7158
                    else
                      0xdc6cd7ea2b23ddcdf0c7a0b9ad91494eeb419f145de3a5e38d1bcf44f3a6783d4f32c9d2360416e60acfe2f3fae95b6d172e1470229d8eb38737a402723844a1236d6615f650b8dbde380f77aeb655c9ea0259593c6c60addd9e78a10ea4da869a6059c79c9e568240ba7736cc664d99b4e41157d88814c77a9f386e2aa9de2d0d83a622add42890921bd5436b9df356cd48663d00905313d89b232c4f8a29141cee173c642e1ea612253cdf77fb09d9d93dbd6920821295e5c11c34636e1c40616539841d9098954665d4c28ccbac98d3e54ce9aca0d256c073d449b150bb3898d63b746c2e4ab9e4e13e7438018032e427a46c35a3235a662dcd366d6c0281e4a86e0355d0be46
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x5949a8ce7a6e23ad0ebb1671cabe998c2bb3133b5fe681e6cc212c90e702b94498749408c0bbefb1960b11edaf7a1642cd28f79cca6eeb1d387c668a4ba2d0dca8ab62087b12730f87165a4993addd041c66a2e3ba6985e10e8c5a7528eac082e6cdf01a3a433c4416ecfa46ed5849888e7b978a3251f3d9b787274ae5707f018a29230fd4300933b64de4a942283a2c15d361c15b2c5419148a7e09afab0f59ebeb4c204acd21a072ae4abec44bea908dc6e094ea115dcaa1dcbdb4acc8b644a8b6db9acdd017b4ea4159ee8558e704a15fcb86d4d64064086728b32ce5afa3b01c4b66a88ae9df400d554cc7a8229a1657b6b6fe22ba662c8ab5e7343312d674ece3797aeeab9f
                  else
                    0xa4c1b5bb227ade041e11de0030fc0d9ed3af3aa30f3f1df331b7875b1aa83398c82590df3d914336fc86e8f8c7dd5430a119d955a11b04d412db30cee48eded093e3a66bada72462ce888f1f7d5005188b86bc691e97795378ac26e7d52ac45022665456a83c5e6aa624a2adeaabb9d893e912b7967702d322c3f8d83873b3a08ff28057756174b913c84a5cb4dce5b42e9e16dd8b8a86af009b2ab549bbf5714ac43297541a1d6a55f10737872157475beab68464b8684dc9a1885e2ef2a36d682900604af85595a3236f3072ded409ab4278f775a77f25e179cacfb8dcd00d0555c1ee0b7b6827726738aba66a4e34991a598741f076edc95125702f61df07030aacba300a1507
                else
                  if c < 3 then
                    0x6439386c8c093b5db86aa6973a96283887ddc1ab2e359c0aed456b964904c01e5d53bbc7a809f6de4e9c8a7a5c5b0081af7bea5ef3358e49bce6164990791ed0010e774d9a8efa2e18646011555d11184230889613bc51c6d9d191ad1f02c96b903704a4045a49fce754467579123634cde8e3c5254da4bc0598fb7608601361b50262f91e9b8490ee8bb727755a0907065d1b3dc2117aad330888f59cfc6b91fb3a4faa02b12aae33669d7b2e7bace4c9a35c7b4e4a8ff0e4d97248a6a9052c92aa15257350d1196898f7123434159a381e06179a78e2dd4b4f1a00379de004ee4d0e269b36226da389491a992b4b5b605ebc224e12dbb62121b865cbcc4ed22b925c69291edeb5
                  else
                    if c < 4 then
                      0x409f16c9acadb0e99cb6d9a1d006f63970cc86423730ac624303a9371d8e8c4716ed1666326ae72f38d78beab2bc7898bb8580886cd01d47a0d139bda1d33780704a62bfc09fa1386d64883b66a14bf0958036b11c16d4bbba72468a8cabbaa63581e49d061361eb23b590085ad94d4028c0eda3c9a805aa6fd9fce9117254afc785c86eaa44a886ed4dc42b450e51e4117a753110b9a3a76041aee7f21e150a60302f9c0f0742e59d38ef1843016df2c9f191293cb99b259cb8d9aaaa001f1472b6d40e40785f9639a8d890cd4d562e820b2466a9b73a90316deef13729ba108a0fea93838417c632275317252b1178510258aeaed8e41132b710ec76c03f2426b27b55a7a47e5
                    else
                      0x8f16b95f377a28cbf51c558547b211336109e9201755abc88f6d70885bb89564924df7d90e7be647a343ec01c7c289547d5e52e10889b9638eae55a18254b87a554736565f5193db808ee2312c1271195891d5782e010020af38c76581ba78f1966cc05ea37a54c6ee0c16cd9a32651c98894ac711d2e161df97fcd365618baaf272d798c2adf153782b739c136c1bc56760ac54067b6f8c4013b2658add05862c426ce60856552d64d0b7e891b892bb2b4906af55dbda16b38f5ca4a29a529113182a54c9f82d019e2791a62b6ba67fb31f2aca34c44ce832901bde9188dba24953cec733a763cc97bbe57c90169bbbde074e5291bb0011b37328c331313796badde72ae15bc0c2
              else
                if c < 2 then
                  if c < 1 then
                    0x52b943adcc1d6aac2b0b28b6f295f8eb15af7599654135eab3bd1ba36f1ca91e431f168576c6784edafb9010b7ac93548254c04efdf4ddece832db2424b3dda5496fac54f13ea5f5b083855fce8558c7eb7f74063964dad4a34ee65ee34d2be5191425388255edf486e3ab81549b904554a83acbe92dfa95e86b4a3b88a15ebeacb8a9ea1d7c3c0148c258a09e033c80571a0c44e3d3a9f1ee141653a8928a39341a0f272f39e256d16555cae91c9f5be4689bd4d839634aa3730b063ba9886c626bf59762d9c649d824139ddc833127abd9b9eae7d8538b55a9a95a4e8d29fd64ab47d2c2fa17daa5d4cc23cce0407c13b1a49e7837c193e83780a4300bca308d9831fd8f9b97c8
                  else
                    0xdc25b5ec40abeaa46f0661dabed0dd22a7deaa63eceddd85b2dc849811ee8b4417adad8baa4dcd10fbd33754e170ba562d3ad14933d454934d6ce9e9d5664158846b62d9f23ecd0e5118baa71eea0e556635c9f9e0c6cc1582a5df96b1dcce2626668153750f0b40a24305c1e53c5309cb8a8788b62c60636b199d4fa2ee0548e40a7a22137ccca532dd199b97748edb4bc398895499467c851d62c9dfc6a10ed1c68894126ce3f805ed024d313917178e2a9b0460013a65498b5b8a7711d88a7b701301d24ecc0a6070e4034aa629f17a2822f30d4f90ba84680bc516a0a0436e7f530be574442432c0e644ced8f5b5a6c430db29a2945a9df101983755ef9b46741a0f27509861
                else
                  if c < 3 then
                    0xf23950120df70212a2084b06dedef6301f01e73e56ca791897ac055e77aec593605b178c24f0df16f0863d744e63a89ce205cf7f897a4b62cad501484c19229afb094e4de7cc3205602c4c3a9ded072b81a0dcce5de7467351669eb14733097c83ce4ccbcc5645f295ad36c3f24afa99a35f2a14c7ddc5303a6766bc61cdc1bb4a171f0938fe9722258a81acc2d33128178d48d71e454f416c6ae1729e74a4c8848f7a709b20ee3a0c765f8ab655245e572f08a41077ab5718320a55e0583740dae830eda7568c3721f107168e48eab1261c0d318731a93c495377d9750228f70922670cd7ba8de3a9f5556b2629c0b3b8266d33cedf06c8da7ef1b43324b6a75566a58a8d361c54
                  else
                    0x229ec4bf0e840c065f2b8900c53ef06e0d4913949cc9b079ab605540359e1a0063c4fc77c899db59ba836789c11356f984041f0f211984dc8fe5e8e3eb5311dd21c56172e52b87ad54450cb8c92e08e0135d2cc1be27f24841707c18e47c153326c4982406cc7076390e5c9bd389d698a0a99f3c1f5b69aebb4888a30a1aa65e408f5987b4f9d1ae257b445c243054832744373b02efd69ccb36ba518199e1dfc57b80a06cbf6d065d96520e151bc3952fa0493015c270a48b449bcda9e079c3d805261d1f086804ddeec3acde9c947cb1274e524a670caf41b12446e61495774b8dd6051c1a38075d6be9f95750729321b9979ae447f315567416625ec188b3184cc998b244d746
            else
              if b < 7 then
                if c < 1 then
                  0xa50f373c165fcca288e809526c0846463f1723492222db479932b015e29e551ce034dc9f4a51c99c10248bb1db4e326f0212aac080a520c4fa6f68df19b1f41b4e8c66ed2a045374d1e70066800c3c417a04e422b6f5299c0dabe529f177c31c8adb3c0308cfb2b26117ad5dc009d1465a3a4c247c10865c11641512a1f66864506875a539657b8a79acceb5aca8d42e29646b3b010fc69cd92ae20d0816adc483115eace165c0b28b2eeeb3a1ea9c3e67e4051042c88c1072a27724a51fb234450c0669414f5e0dc246938bcca9137f5d2d3bc0a20e02d6233d37654150f28c3bb580f58b32b6162dc615b003ec5acda0f31d35dbd619691cb2918105d8961af50dc432b042ad64
                else
                  if c < 2 then
                    0x6567a7465903aee5470126924b705b318421cb9d93df9d6e55b1a883633972c6cae5fe4dda9a953b8193544b581f816127262840fd8c8c243aa46cce57a1a7d1f21ba2cdb7870ac4a7b712618381ecc94c887c527333632395d2d698a5ec05fb8cf6c8525b7cef5d19cc0096218f02a50303667cc8348b9b5a07d1b3c7419a0db9be0cf582713712b242769af8143ad32d8ee4027f2ad46bf3c6e33217ca0a5fc6564359e539f0e0dd9ec90349d66cc3c36221bcbc89b81528703d0794702aa3d8fdd2efaa20c526766494027f6911b58277745560e60874178d9b06aa8ad835b746e8468774b54bc83c6f9d225b03b830b9e24c7ec2aa9e3859cb03d1991ad975d2e8af1d820d12
                  else
                    0x1687e76b925c6233536e9953932e09e622e390bbcdb19a2c5aa0013f27207a70857556ed7cb953d4400fd9a5f50b9cd1deed902ad151442c5454ad9039dd421fa5a8bb7051202e1581c3c6d274db75f53b0f5493f2f2939f162ae9684e75ce33b579b14fac7beb48ad5cbc59c42e55ba7916dd8263bcb69fa5d9c87d02ae3c222ab547a141b7415d3981a0705d184422510e5a066766da2e3b7d3d2a6341e0466a21de6d3979741d734565c8c7ab39635d1a9e7a0dc18acb8a3c5efa599021af905044a16c045d48900ac7e178226a66baa9d748ec8acf1ac502dc76a3054c3dc2c09e733459b0021346937a72091367bc39dce40e95d15d22c5156a5ea5fb8d8638cf50ab5f906d
              else
                if b < 8 then
                  if c < 1 then
                    0x16a87a5763fca8797c3666883473f3eb5963eb0cf38917379b78e3d504816ddad1bf0af48af89819a240adf8f9f1bb5f65c7917a0c17a21857ad20fcc903adb6eccd9c2559c97be6afa5e22ba67c92152b098acb35ec0e8e20420a8d131a89ab7c254de9ba63f0642b688b4777cddc23976a68f02dbe4da641fb560539862f600684d886159a1282491b229c5fd4b923d05ebc072ea0f3b7d454df327b0bdd22aaf7188216a9bda08eeb699991d8e405aab96d803d0c8bb02075c8d70899bab5db8b6b02a412e8439dda7c6ebf53a9eb17e45445c79c4b9fcd3e3479f0b0b9b9f83adcfaed29b4eebc03cedc3427cac6967f2ad45625d4209f4f2ca75c79eaad1c1d370606358a04
                  else
                    0x4072c0bc6223775493433ca7ab5c0513c382cf398ae9eea750f551c58d34067aa1a4b9c206c3c018d161a0ad485e50c028bdf42c57f3535a0a871520841ce490b499290a3c6aa4ac04182eac50b53c0098d66a602a46dccabf02d8d736d4bdc3ba3ef7851cae058da7e47809a812ecc7330e4918f088d95f3dd288da96d5d8a8381db4ee20b726c054658198a3361f21f21e2b109ca43b2d965af672a1e6251138d9e80f044c36ae9f36afa876e05d925fa6f55177a3f89287ea762b1d7666b2df8e4ac1e37223032064254470f535a261e2e924a226d585856f074704415da3d1d9b559ca629c697c0f316b6698c1c0b17a65edf9a53df414a1d7140ddb858c0bcbb0459f1862df
                else
                  0x5269a5e0247c2cf97ab992f1b083b2646d26aab54735a916ca19a81d37499f15e979a271806777ab6ca340ef21f102c32937ef91d0af78d4fa850db677852162aadd0eb10f698dfb04c00046a564736f198017ac6bbe78754d3391880d3055a40355eec246980fa1e57722d1c3b85d835be28e781f502132402e97cd53d5956596a96d0062b441a759e82b17ee6ccd5f78ea45f2def0981d2d8ae7b4f20516b8b1c84320aa74e469a6deef8404f042e9e5044234a21f09a6a7ac3e1833505018762304eec567e2d25a154a4e31e74e86fcfaca3d60629439df352d7385451724a42c9cbbda2a084b3825dccc362734d5e851782f93027db2ead276bc62648af16ac5092efbadd665
        else
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xbd28c9542e987d9dc6a8f2a9ba4ccd5de69bd96bd42975ec21d48686f5655cd3c77491d81e12e07b19782b6757605bc17ced0ce5c56f08640f66dbde66288be263dfac373ad6867c9264d2a2393c4cec50293af7a4ada8d1e5e40efc6760e5bb3b2e12a00cecca4cdcac67a9aad1ca14e38dadf947270b0652e02535a06b29068538a53101994f053529b5af3a75e81f17308baa034e65fbb9b8a48068581fab91006e492c053874593ce30197860232fb3bc1c69524ebb411ef4c8ad3b17c6d3f13f4de93f05ab45f0d0ea2dee5f90b8cde08c200f0270f4e713bd47f156c7720a11b0be4b15aae3b26d04bcc29dc49384de025c6aa25916c95f83be9593b748689885c18a6e897
                    else
                      0x51e2b9a3c8c69ed9dcbf95a3e9d89d95ad528f3edfdc8a779ed6e5cde326dddd880f8b17403ea87149f7a71adc81fd2f5129af7463d08870e9b9d8fbec3aa5cb0b3a001bab8b868cdaad0eb6e7f4a36a0f9d2b588eb74bd133d0c6ceacf24c0d643441c897475802d3661c8371d2419fb8f384d9d8d2575fd636d60d9f143d25a2d0856f531cb9645b9f8e1430deb8b74e630789e2b8a8734c89ea8a446700958e0d2602def333e9f0849d6483b829b1e12c0011892049978f2284d29a06745eb459a710c5e2c40a7c7bcd94917e9d98e62e71c30cd03d0a44b1a19765e3e55594646b5c08dcc4a8c8ee1853a1aa3bc7795c23a6f77385f7064e68ca8eacc24b22abaec826be6601
                  else
                    if c < 3 then
                      0xe793364dd6b05714c549b187a9401a50de210f3af6b325dee728021c91a2d1a243e56d153a2c3027b91e50c81578a65939f151e9064033740449aed38dd8868ab1437ee4e2128528c20f05c471dc331e2660d45e0a3ab85f43e6e858a15f276a4609738a2215a61c91dc72708ce568563d3254b5803d8ae6712bf3a2f3d5634d5fca94e390413876066e35e4a53b179882dd46593d205c566e92f1e9e5d78811012b209c26e0db384d0ab343a2c8b3cc6c0239adaf1eed82c8ca0d83482a6899a9a1cbf18283eb37acf146ac81a970627ed77b8750571a1e46ee0b0ebeb3226348502cf904c7971fc8facfc20ad100b8971e09a29d6451d862874da1aad165c9bba8591b1bcb3bd2
                    else
                      0x1266dbc96e53d0ceb92b562cb222db05f8e2247ddc08e1100c79676d828ea7c60e1196db9e6e76f317f823349ef27d90cf9c21247e6f39e44be3322e38eaf55208d76853dc88965d130c52686c1ee0c9d117976f3f8dadbf0d6b826b6621f837e4a71ee54ebaecd94b55a42db6dd6510c75f4df01129ff08bda2fa146e691ad416676dca8a0556d5e7515138d154f9699e839f9b37cd1e2892c6505268e253145a6399b90ab26c475fcd8509f568327d111f888300f60e698554c61bac812b33bac55e1929410c6135b2ebac081516e1cb23c651e9cb54a34f8b07aab0a73c696f3052c6513232365076539d7b945c55685136b07db00f8f3626424b2df6b9bd5a044dae9f7a3972
                else
                  if c < 6 then
                    if c < 5 then
                      0x7f5e6c1f8b7c075861d11e9cc200d332a3733c4994433dba22054a898c4c73c0eb0aaa14dd6608b919414cd065ba25b5ee3730d6360a8c719dee959012a642c2faa1bdcdc1f26e6f5a513a4b10450122da282b3703c7eddd18647b7b629701ab8449ef809e62f21000687d349b80493a265b33635523aac8a49678f1417bd0fdd1a04aa300791781729506ec7564cbccba8b6aee40d746699864b12ccf43b027337cea03f2eb3b811cd78ec67dfbb09a127d0edfea4060ba02c47b26d34ea1a1ef55614db3ed456b2b8b52988084c3c3551409222a12aa0791d443056886a0e88e7e4ba1b032488e48a9a911100dd76d4a6d69733392bc7a3a5187525889707d3d98f02d6b4a464c
                    else
                      0xa508ab6f6bbaa6576c107aa940e0d08691a36cd7de4e4be1c0de83ec936a4b34b9098039d52246bd40c7a6ce948e7255e86b187b0423c3028bda61ab3212791dd1a7cd8eb12016ac16980dc799de97c61ef1b0c844818d4c4bd774c0fbdb5c89a9ce1048dcd5ef6b4e6cd7747cf56b4742db90ac556d137872fdc9249085ec0d92209ea9874312c9734ace3512e5020cde08d8038d6d7a29bcc371cd6868f44d4e41994783e219374e25922e9732d277923fae524598915fc849c7895b32e027b4a89a4d771a4a51d9249dea7d8e4449eab1b773352a45ac1def1332ac0247ba95a56e6edb29b0f1a0b6e3438b133845373518994265c0ead31fc08d9a71b83e0023d3a28a1463ba
                  else
                    if c < 7 then
                      0x781a862f98b6749cc7679d2aa0e8640f0458722836c3cd1a0ad7f091e15d2cc59885d0016c80cdaeba75c898ab5dac95b4e3800f555d089c90d3a3b5aaa4a963499c0107510341d0dd4cb59eaa7458707044e9a7614719ba2d40ab5235229e303ea46ec42a45d006f013477717b0992b7b92bafc08b8ca27874cc59686057084b747138967ce249271369f8120ebb2aa01ce572a4cc8ac571c9ab4932ec33abcd853cae08d535221c677539a2c50403245d8d82638d7962973461533b5a82d69380ed216aa0763a50ddcf6e432e6ac541dc8c11c77904bb87bb5cf2b7875d315a030b67317bd83d2a893a5709da741697657b5b945aef3a9c4e9ab466534c4e313e5826bd96c05c3
                    else
                      0x6947786f5aa86f00d5827adea164702444034a4468d5d9b8076d3c5b9983aeb127acd78c48459cb00dde57654e9fa095d972c830086f1d52693eadf500e10598bb4d3eba4d05e1f359a0b143088167890acb6c0740bd9dee4613bb82db0f57ceb86ae5593ec704936988ca5a2193d780578d3e737c9ae1ba6baef1785b49262a66bca1f99b73f278094682e40ded414d69121e2973d43362b83ebe92d4ac5e01f6ede1539d4156cd943cb4f311839b8ef6756285094604b4d4727ceec25abef94cf8aa6caf30e1ed91b2d31393b98ba973638775cd95f3da68c8d6e02cf2d22c5a5876aa35d2bb1298a8bac9600fb45c29dbebc9cb133ca76b469e5cb246e8b853c761e6e0b73692
              else
                if c < 3 then
                  if c < 1 then
                    0x9e2a99b2f126ee5a45678616b07d6c0a5f78aaa6863a91f90e3fa002108a68aa4b0276216f511b2ca880e48a4835d14a7ab6c1df62fba42168ca94738510df2562bbb0c5fa05804706226de89f4425cc2549ac0cc1dc8653297963177d89c04c0481ade4a27504ee09f5a8ee653ec1e299e76cd49710dc00843288c29743f7b4b242df6ae6a102fa22f3d5723ae9ce3e63d69c68212606e191409ae842af56cdc63ab7e604cb362e6e687e697d305b329a4b529631a7b1fb6b02ce0c15801103780d750887102f49864cce89dc0cd908224c9d0f58a560f4121dfa61dce64f72b03b6f9c52d4cd0526e44490ea234a0487a4f60da92b449ec637e9b148377dc8e427c9222096bc3
                  else
                    if c < 2 then
                      0xe67ab4eec75a6166892e13032f12ce6b58a82625a77b645d86b2d752794eaf99a3b6f4627b001cc4bbdc09715bad95e4a392de27ca0c8778c86b7bc21f332dbdad919b05a7b53a4d4a2e404439f5e47d5a251f0c3578dd99c7b414d6d9062993f30b30c1d606ae0f19bc8ba501ddc08983240e3cb429256285fb144fbe6d516832af73bb481af524913a84c7e8eac7254dfae25b076596729abddbb6646b15254a377e9d6810acc0b8ad2f35d8dfa54e845923b5c5f42c12987a0834144e2355b6ebe3869867522a8912da7c1b5128a0c445e5b29cb71d3a0df64b57a867c180b83baa2cce286914c0a9bba479eea26abb7dacc76e183b8c4270d14ad4a084e385f2dba19638de2f
                    else
                      0xa04ddc28036fdc7bac9d30c3eb1c41013492c70cb95b80fb5cc6457458ec9a6b43e62975b008decabd352f6bab2fa897aaff3c41e4143e67d04a9b78b9d21a6810d32474e91a360f558d5ba8bc8c7674a958eb97ba9607e34bccbc729f2284c00bbc99e112ead9b9f93b2d8487c46f58f0c9b3b09adbb6ef34b8105df1f6dcdb77cf80d532095480b02a4397bb67173224e729daaee4ed445fc513529a732bd4f2e3d103285e42a2979cad6b509a6ebb0698617b75f3eae7cbc43aacc8a625d1753516e70af7c5393024294c4a4bddf0e7ad2009979b0aeaa1141da27d5d5e90f444f1c0da91641c522a8f69fc7c8cf9c0e5af9e6abc77362390edacf0570a69858e3673b9eb8050
                else
                  if c < 5 then
                    if c < 4 then
                      0x4d173a400701d79498a9e4c661a5c07fbc1c213ee2e6d96c8899a2d28dab88dbaa0a6bb7492b67973eb1da204bdd4c47242d1b33382792c1a37a9943cf751184bd2b5886c932541ea75acd91bda38196b7c1b71dbce6de1a9875f0f7a01f90d9f0685931b874966550f270f95dcef4a8d15392c2674dc1d250346f6af8eaf1dc2f7c485350fadfd4b051abb76c1405aba6db342543c396e133ccfe12b4aeb7b83e7b166e4fb5d3e3bc8cbb7f38a6c8ac95a61e31264786b2384c264e8a6094e0992b80423476dbcb23b492f800eceeac7f072c8191899ced8ba4001108e05ed973ac352feac1bc16035ee13c1e0fa529c690769e231f3f3cec0767464d7d3268038022842cede51f
                    else
                      0x7dd7cfbb1c8d9c3e99370ea7b0f002aa974cc977a9705ea8c11057567bf2ec33e121a61b2639849150c06d592704010a82d74bb443e28267ec91751be58b96e62518cdbcbade1a172d38cbb4c8195d0981732def6a1eaf281369dda4b4bfb6830123571910c61c55336731c361292a61fe098151ad760cb4366d848956a3b6f220a2a2f1593ee512aef09d2671646318162992ae4dec76ff2773566c8a104fb510f85cc8d6351214ca5c015c9005d9349d6f3e27cdcb075acce0ecb2f4aa5a030506958c53c362f984bfacca1a8e77f0513a15bdf37ba51ea2e2d652de9b822730ccc81c01b22040513ae41dc6e0a8c6986349c22a9ccf196f2c477ccb42ec9341b56e1e1dae8b62
                  else
                    if c < 6 then
                      0x9f175f0f9a50b35481b09b5a18b15c3d35090ab21db99c4c56f6d91ce4a9adad13a559089da5163c6d23be44da071d42488d55e4cdc969ebe18f9db4de9516ee7606f1bf2ba43e916ac8ad44259a5fb07231906d726f0aab69ef738d956fab7141bbda170c655bc8d5b8786cdc89001e3115e0db549acb5538e65ab1d89c7239ae10bbe57aaa9e790735ab5d341b4b8d6c5619165f30128b14d8c1ce09fd75d3b487108d43d93a12c339041c4dd1c6749780c6c5457609a8e7fa614cd1f1db51bfaa6adcc0e14b517a4ae9a234837c1b679c4d69b22361e120e95a3d5101c77aa34a3ab4e9c62064da54076d7703093a18a93cd8214350329addd1b47923474f61f2ae01bb1fa17a
                    else
                      0x81959f0afab086ce86324ed7a6c7c4eeb6a1d8fb6469e1e0bc62977843b89a550539fad8ad782e31f57ba1a1186dab6656459be07f1d3d024de2ccd783b321477aa7208d966009c8bf8a58a03b0faa2024c7352d211ee6531e987f9e5995463acb446bcebbfb21b4ef9b9b2b5f82ea4c716559389a688af763212b4d6daa4102cd0f758b7dcca64f64d777c4d26201c795130e1732f634ccb23b06137911b3d75d662607e809b46a755ac590416e9b5e4fa3bd3ab0e51211a3120d0bf2115f044fc2ac434167e06776d9fec64864ac7b6f0da6f4ebe9875e851c4e082511f02c5b8d2a4d1779f341d274c3220ead15340ca9801730518c50675ec978bed0f6989360e785b6a6496e
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x873e066f9a18d461f59de1b80d32a89e13ead1ce98bd968a3cd2719e478c3e551e596bb13465eedc3bf12ab52c9ea9b0e181aae45eaf95fcc6804d78d8255c923bac65e9e6874e9647b5a6b00aa5cda1fc6a1dd12eebe9c8b2a776c2432592dbbd13c1d20812c787ddb00d32844a66d0a32715465e1b0c8a4047b0c743ce4a7ad0b456aaae77ee3fccbbc96d35933cbad21b2c74d5b179910b60016e6d63083395705d21bad9f7abdd45b04f7ba6e036c695c8d62ab8dd4491eb3ced38270919770e85e9cc01a5ba0947b03180ac7244f32374c74514f32e560c22cca20fabc30f2071e7f1eb04c9658bdb225bae7acfe4c971268a7c05cba699575dcb813c9c083b2ba179017efc
                  else
                    if c < 2 then
                      0xad742555c68361828dccf9d721e7bbf2c94480cc2ba31174b02bb2dcdccb439befd56c73f1ab833c2ed942c9a641a6882d2aed1c80ce3c3c106eda8b05d3e08d36e90cb2848fc5c670eece7264da331e6754737cc26cf904049135ae97325e8aa672c1cf127525fe13976a9bc1c59e9a45201083c0305c468e3af711c5ea9db1a9bf251280921cbc4ae096e7534f73d7d13a936403a1023265cec23856b7a209248a9331592d9c7021a74e6e169a5b7c85ddeb329a4b46d63c7a66811ba170120e5574742ddd5ac7e0c785b60bc10aea07ef9dea92ee5963cd9aac43c0cfe10462aa6cd25f68991973210092969e3e801d590f844947c91115a776e50c7331b050854a34e4af0
                    else
                      0x4939fc66ed14606c5884a3426ef3f9b79dee8b2b58135649637cd35c11f1dd72e5c199abf064f7e7193ac81036240c37ab62c824642f93841985875fc417314e61d9a4d1979da8b9ea628cde5cd231b46a22226f85d37ccb631c5098b74e4653eba5269c0c0642e1d64090eeaaf9105d0d3c5b941324656e4947fc46b63bcf8bd245bd7b575028e8edc0c3bda966fca8b8386c9dc579a30af587706556107c4664eb009d8daf8a2226f5985206ea7570764903d264ede12641904db6e74c8775071b9612f571735bd656360d61950d5469d92d310b68344134e1dfb140dd0e745b73182e5075599ee3c71b052eb8306668eb50d4fc36ed50fc39e1fad813c36b0172922103852166
                else
                  if c < 4 then
                    0x8ce454c2a50a94047b99d796c44fccc76475e382597ce01b54846cc05005c8ee306c903b07cc155d05cd1560acb959802eb4b66eca561cda3506c29e7b1e3904419cb375087c542ba11475d8bb29706c640376392a94147100e92e3cdd040c75f31ccf35790772e34607d412d9d01696ed9bad4924100ded4cb96b1d606e2cc48b94cfabbb44b4304de0d19ebea9141644d9902d4c863381fcb908bd26e1c939437d5a68e0dfa6fb232009aa85a99bb88019adfe9af0746795020006a02b8527ad630da17f7ac640c36f8cd4031381ec29d71bd2899d99d738cd0eb93207b98496b782e41e62eac68adedf2b89d33509397326ec8cbc86adcd976821f4b042ca75edd891b68dc62
                  else
                    if c < 5 then
                      0xc010e572694a7af352f02562a29bc08b3a03dca48a4798fbcab0c42889466de537ca2ba41626200b8b255764450d6057cba9eb887a4adb2850e739300bd5908c1cb2c8a59e0b9e0735052a88b15e84880ed6befafcce81e40133b1d95581a3947a4cfc353f19053e5a7856d1d77077745a9eeee40ce0d8981267111a74eeec1ce0b801677ca82834466f004ea72a8dd99b6646d9e6372741fa048786153b563ab548ef4d47921d526b208f0d59d1e06922804a4c414d191164526179517ac07300db87c1d0c22405eb111697607820157317cf297b1967101f883048255f1162fe968262938b2670879b0007bb96748d0ce2718ab6e12511e040b813179fcd98dcd6c4717433c0b
                    else
                      0x953db4c6795ea1901d55acca16fc52787e0e85c890ef49812504a3e57a2ac296b55fa1a54d97b813c9ca06a136ea491e0266d6952a75e034cc2032a5a6426264a3557552b5f3381001c26299e723c1d1c649f2037ac2484afcb7d9695c0ade5fdfa78993c4e122596d2b4693d0b7ec0a50441f097905f2b18a5008f19933b89adfd079e8655aa22ad43226296280e1b31b1e96e75cd93e40b8df1917cb1b473c65fa0b1f29bc4e5929bd3a5edee50ce8cc09a886a0cb381377ce221868e6436cf2850ae15e73b98873e5d9a7216915442aa53457dd175095897724297801c9e1e504dba4d879ad58355b024014eeec470c4721be5067274bc0d6860978e5ac1498b85e7b633e8e2e
              else
                if c < 2 then
                  if c < 1 then
                    0x5874daca17645ca7232eecb579d48e5c2d439e22821f4285505563e522f3a949adeea2e7dc55a4160b6a3c9a8b0c0cdb6b0b5a528b760a469af363356e06c54caedb0d62db7c8588401de718f15c714d51a65629235932646d536968137aa22a562cee328e9dbea6f057858d5c6059da3d4f09e8d7df09e533802f94145c58a2171151580b68a67639944574c68af2247c93413f5a21a7c9e186668bd0c39bd3b492965424c307dc74cde5b30d6178b2109318157049dbd152cd67ac44de2610892ca0195ca3451d70bde3c1ceee8554095924682b6a66a091825a4c87a316399515d77b9e055c5bc11e4434c34fca2e410477d68a1fd8a5830de7370119f6977a6c84919fc99844
                  else
                    0x6a824032e0260c8578717f08c9166bbac3fc6bc4295901c95631deba0aa97e096f1c5d6f330a99ef3461ef6c5a3d56400e79cdcc9896aa08c57296b6df1c955a4a1e77be77e17cd59c35338ce8ac8a7ea39e7eabdf931bc3c0008115973077bae979b8b51244d89739aed44cb8bc0a1f0e873d930eec5ccfc24b88dec2bb0f067029687c53c5ac4f464de2bdd749e04134f2c974d035e20d56d11a3934449d9eeb1c7bbd593c0a0da203e1a65c2b1807c46f77fc55fce07aee128df535ad92683c51638d397a8f2b9e50877c93c7b89d9b83ec99fceb952d8464bc35de8ef361072a1b1256b098e622869e53367e71828571891728c8393ad10d54dbaf506846c70ad978876767e2
                else
                  if c < 3 then
                    0x1013595d959bcb73b32c118ec327ad131128b7678202952d745686b56b7388d3061c71ba84d9dbe6c71a2976c4c0ec0b3e2d3096fc8abfcdd8e37a42bca6dc1dd5d3cb67b84d868f4a2a8d065c331931ebb48e80c49a7c2409951a0c0e8f97478ae98d72aeef386bd101b5411ac2f4dcb298678a22a89c11dc593776728a107b5aadc0612221059ab82fa161d19c505e8e968de42ba71c922c97411ea68b585ab2881869dc82bc670c9909a23d8e6263f04887e38d31e82a95b96075e600768cc2592f9bc9a30657232a2779a5103660776fccd9887387ec95775c1a452cd0aed02d851fda60770c391bbcdf0a631bc6cedeabe07914315405e620017a28e12f1d5b9f37dc3d1e75
                  else
                    if c < 4 then
                      0xe95de0ada51a1e082551dbc5b1a14b3c9d730960e8c4622d2c25b66a392193c7f0a49f231c3c76c2721e935504305756c7ad5583c0c5502d1c83cda6c66adda14630dc8922e1f97591e80b014984ec03bcde24488b42dc2a550632692c2b862d5cf3425a60dabd4e841ce28d543132c48a3a4254c624232598053575e7dca80e1385462c023a321ac5145b0c0e1e98e4840d31e7aee5596bc38b0076e9dc6f88532902f6f63d548fb5a1a55b68454b30e507ca1ddf116a95e882cd3dc546e0768e482db239261b99666460c3950c925e21e3b016002575083e9c240f8b6c9410aa68d6cdb0f915f25236a4b3850a792d93bc278753428d00329b0e1f5a2775c33798ae149e2a3b4d
                    else
                      0x32edc272beac5ba029b8332e49cc43356c3160deb73896a5016c2103467e41d834155ceacce7330fda1a9f766a784dec40c27c3c87ae383d27308160298b571c20be426cac303dce45f2ac35bcb143e8758bafacd522da0adcd3001af96d636da1cf1c915268c33c782131add29c6efa1ad3ba2d13b5e26139cd9406a3ca62211431ddb131d5103b3d3ddb724462d2ce01cecdcf64c6887dd74b04cefa28de1b9d87768bb8d773a3d9d0d65da885a265a7aa5cbb91de538c1199701d944440c680c94699dce6c9eac25716c9298d32cda59c2fccb6a7ef33244435128a70672b27cf185bf1f31b77ef4539645ccaaf2d8aa73ac79b594ab888a0cc70abc6a9e3c2f73c6c5682edc
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x3381a734f4d0ec6311d758afb61837477ad791e18c60a783cf7303a6650e003040ee5c0f39f29685fad48a87c95ef605c0c5289d0e126fc9d3665b24266e36396c5e0079747719f325a3e21ce7e52fa4b5637c501a71ee478470cf24e8de00b1c401954a84585b2ef41333d2d89b8647a1c30935f7b83b4b4c73a05b3240dd3c4b2238b32a051fdc4a2100044aee67ba9e37b47485c10c5b1a2eee8352911f6a8529643d38c9130f30d4ea90f7f462d78c341405ea385278777766dd83c858d4d1a5f72b91b3966598dcfe2420f503e5ddd348257924c4b75872eacba005de050ec1aa408418e1d699d9c1a38aa2dc08217252c127e1eec9ac83c3c66650c42e150084917a130e77
                  else
                    0xb3cc5ce36b80520f06f35908bd02ef472637dc4d22d29aad7267b58df4bb0f14915d42360b7ce75a60c53e65a2ef7b586fb65cc1551d4489004b83ba0dbc672942238498c3a2a768e3686da56369b5d12118644780836c5f079bb48c4721dd6a438038088e121e78473946b0804cc7c2d94a5c210eef45d1c48c58ea0111e0073a7385f58d3679e1e029595dbabcbc244c3325878e63e1846ccec88de74643d6d1c276102b5279070a776b37058fa699fb0156c600baf69b3aaf80f8c1e06a735a2da875d212f0f26e44fd6f7037dfacc46545d0012e7bdacabd1c764b018604bad75dfabe7d37cb54a9cb224ca183b537164820855ea1b407bca156d984a65cf7b909825696f46a
                else
                  if c < 3 then
                    0xe4404c56f06ca12942d2a689f04038acc6b0623e49a46a7b88ed1a7d1948cf85c20c03094e3640451617b516c5c13547774ef558b5c43402178104a8d5474c9cbaf6c2f95934a2c30368d5de00af6a404944f0cd14683a9655ccbe36ccdd82e2bab684cbbc5a52aa46b9622d1ba04d2ca98be216a0bb30f11d721b741b9b86ba356acd9b798c815252a1c5397ac24d483431ea016217065bc8e70cdd69b3c6446e4d4fce8fbc6a486b353b8119618b575e0a00a6d7b520c71d1698191e91c071c7b2a6d9b57be5674e5474d50627092219ee9c6dd1f1690af01d2a27b864852cf6302cb9900d17073c0635313bc029da11ceaedb598d318c602d89dfaf71a9856110a5ad2bebb908
                  else
                    0xb3838747a475b37a3af0b3fc7a92d448d5735332c5bcb36fe564d9617ee74ae219a074340b21467a1352f324d9610ae012f9b59971b663484ed49aab0bb6c3717367d9cc0bed25b528c23977197512c20ce3ab688253962fc01b44f261a341e606a0165b7811d9f6935e87502c79779bccefa8b6b2316cd94e402b98482ec50b7b9b886076160b3badc085f52b0f3edae5ec4390ada10d940e3a1c8324b51fde32d36e8a0ceb16e29f9ab82019ec6e3c1fe07a8e5506b0c97590eb6f018dc5529c97903de1f49a4d91a344f1da98f44876cec19d1e6882e9b8ae57bde5345fbe9e22c0e38e318299795130692af306ae8548ad1d64d12e4c1d0674243d4a01e9632813c64e0c16c2
              else
                if c < 1 then
                  0x425386d549c55a5dc03452002dd2d1e4db8cbc2e24c974343932da121054d125ebe61435c38033ed05527d5a94d8ecc51487d33d51e55701d507a200cf2cc133400c29c1ec2b0197174e4e6640cedd794c12e34dddebc66ea4b68b7695d6a26e606313631a908e92bb484789ce79cf574292b9ab15363ca6cf77cd5c4c72397a471252466ef5b176563ac9eab5d2919e4679bb25dd8eab74451551dccd52eda13250dfa5b8c37cdf6f36c4a99e687b214749115734e62ec642e975855bf1f9c03094689f478f74a6054a97f76627c8e7cd68d4f930c42bb41d6b64eb2d65201bcf5dfbc517302b8cc11ed0cb4c99e5ae2f9a8701664367cef8dec68b55d853d5b5044ce64cd27cb1
                else
                  if c < 2 then
                    0x9b5d9c28f06b50ae468402d5b75d9c52ea99b494c0da98cf154de06818565ee41b9f6ac095252f75c6f585a68a9d6ced0ba3795b564a59be235db3827704872168d1e9bef4e3794a54010592f96849794989d4c249d45608e296da66536cacd3a239334c62326722ca02276bd2e9ba8720c5d027e55eaa6322b9bbedc18ab12161a719486f38224a1ac22f3d6ab1ecf6b71d9ba56298b407312e90acd070c42d83dd65523386b7c986fe19155262d5d687086513497efa324b77cab6519fc1b50c018335d060972aa3b67d4227371a38f48218f310df0ef2b455dc025aaf4cd5ab165102b2db422b4d258b7a4f6cbbc37f72da0007063a0259cca04780ef240f5296d8961641b6d0
                  else
                    0xf0515c1b9a07c53899ae8e8dbdbd9f3b63b782bc1722f9ed2c80c9dc9824de6ec217cb8a419b77b67c1f9235c512e8cbb94ef9ab9595ca8b382a46d4db37e2e40dea18402ed93e1972e5513caa0b84e36726c808a31ea1c1fee6556f02c592076aac2a601d174de3811a8ccaef5d5793c98b88802c54b770686bf3c535ab8c545a26eaf893bacc4f64b9725554166d980a51ddcd569262a9077121dfa5dae3ec8dd0c5cc85f03505e03df68891e39464d036dc80d50d3450db15a35a4fb84e5c3932d01cc90fc9707494639e49f1009860d770175f1b99093321a6e4a92fa24f0b58dd150505c60e64ea5e1876273a269b2891c17f03b4fd5e4108e12f309479d9a19ef290acb37c
            else
              if b < 7 then
                if c < 1 then
                  0x2477f0516dee45b6558b4c005acac8a197eb4f8abc19457b1589ba3ee10880423380d33988ca4d729bb400dd9d1273f6e4bd54505b8672e3e11ae218aa09f49e7daeab5a1b8e33af1dc69d259c5aec135be940d89cc842868517f2d14f3e5bfaf136b555ac6a8eaba6d26954467634e273c5665817cf4b09ca87f59e82197b628349d5d437a9d6e7142771fe4ecdae5a4cce254ba821a0955754c92e900341d051c708c5699e0ed2e6dc1f2fb2c39a157a64d6658b3dde643bc3a90782c8ca8f526661bc5d31cebcaf2c611766275d293a47178346f230584dce4e7af22d1c3e4ec6ee79b408a8ee48eed2f3cc9c3098c8020dcbc3d3e919a5424e0fcb10b75c98643f6744780e6f
                else
                  0x648ded2847a7a1acd93e56cb339cd5f252e0a0eb04798c43e94c3063b40a6e9c74b0a14c2a8d606651e312aa75a088cbaf26afd8ed7c336b43d0c66ebc30aabddccd242e798a029cb500abd9b88775a66ab11a1f898cb735b7dea6cbba8172dc69bb8138a01682d846bec787d3b17c26072c0fcb8fb13c0257208500258ee5b64e1d22852558a0c6a501eb99d27b1390595c18bb1800beed33c99e39a1b6a8a77776a083fb7de18c697a27ae66af1c8edbe3540cc658215c05028657e4944654acdc84bc5a04bf77b55582d7b73ea64c796064a9bc70859eda165c1e2cc7c9fa6f0b2c6291a448a9501987b4cff3cb0e781979499a1dcd7492166c805365f6c0298a16d3a409070f
              else
                0x69a1cfdcaa71cdfa6717c0f99d91e9e6a93ac4706c673257bd4ba9ac6b0dd26e0f7cb92ba251b26d5c14217cd2500225cddb8509be713bbaf7e31b62a56c4cd29b8780a7df9f00201804086b214f982e2cb934e561aa9eecfee15523acd212381e9b2389f0a0be54d2261c3610fc8105a590952007a6e62ab8e059d66d8590c559be85a1a8b1683c1505937b65b68d92398bae0928ac3057de62221d2f34b7b8079430f9773dab820262f62d10c88e9614662e56b51c153e595549d44c7abe9b0386c14d898d858ac86f3eb0da535e7765dc7db858c6fd223f818a4eda9c38579f5463541d917206ea2d989407e40a73da0cc0b7ce830e848ca1a33cd1c062c448e61d13d1638506
  else
    if a < 21 then
      if a < 19 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0x28016ab8056760048fad855ed28b31a0bbce6ac372f18d2a218b8b32e3ca8f0ab261feb9868453a70a79c89346af3dc6ddaab368de36a94961b8115d1f7cf7accbf590e3490646012d901d3449f71f7b7370492356c3d5663058d288d3b5cf3cebccc3b9811ed5bb9fd998f16209e9849577293d425713d509920cb5f207e0612e4d977922b419e0307a330931481f3a780c430c63996629779e57a04c06c8bed05352144561543cbece987ec4344485024782726c44d9a2ab261baa87c7b71164ff148e3567149764bcf2d2c971ef7c1999f2c44626cbef30201b6aa6ca2889a7e4b156b34b8f1aa4773f740a69dc1bbecb51375a6bd6a84d10eadba5f375391d57b2fbcf217ed4
              else
                if c < 2 then
                  0xeeca8e84aa93053920511b4852abe3b4b5155479551fb72b4f8b88d6d448a69613241e2e24cf2da1c59211b9282b1c289da672525ec82e19b424762079e31a11b30d6651a1ae45353e0077075f289d0cd880f10759a3e271379fdcf56b68cdd287991b90e54b8f57448f6a64939321627bc48a4c5fb308337b965d0755e17a13e92467572b8374e6c6dd98e386e3b84708e4b3b6e623cc12205f1766dfbdaf291366dacc17b1683170abb5467236b3a65b2832e729b6a98815da88c6422701635e994a3830e5bbbe3838634e5e32e5babd18128c9554806e9cf9dce01161c0a5434484b798f0dce2432c1e5e6e0e999eadbc4c8678c6bc0ac0c1b27b7c132defb073ecb7ecad21d8
                else
                  0x890dbc14eb29f15cbc303ab60df8e0e1ae0d1a6943245226b0a7276deeb4a19a248629682278daa91dc8655ec32e826e4e55c12a265e1e588a55e53022ed44a6f17c2dc89a6da2a75e3099559a5a5aa9303f71d732e3c860d9c29401ae6762ef9616bc8704723791e82269ba669382b03179b4f951a3aabc7c68794c9135ec9d733c32646866879628cba38d883e174b68753466b58142ac9d951a2d2dd1a351fc2d1035f3726e8bc209b0ee94ca0fc6ea319934d94c55132367da0c3b416e4096291e1df5d96e2ea20e304b69916fb30298d9d5bb6fa0151b2de20100c39026a2410c26a4f6197c649212552d221eec2ef46d8f6acbb8b4ef6a87f3287e17367460d65c2b8044a8
            else
              if c < 5 then
                if c < 4 then
                  0x31e0310679898ebe807845a8e5833c1c9779e58655b8266c4d001c649a5eeb979fd5136e7b8478ebcb6a67c44266991f52a99da568a828ae4d0e6268b9d39735d017a289df64bc2f46d72f2645b4c10808639e757a34a830b2e79d1e687a468ecd29f8b8a8a83d901310988ae8215190d15d7a6e328e3943cb5044976b0d9d35b131e3fbeb6bc6067ae8a684a43639482d26508e541f16023389bc442c3a326a255798e3ba22535f8b6dee4688927b223701e0afb7b8dad5605ebb039d17b0accaadba36c8ea51d615979bc7909be25ebf2521cc1ad360ccf2d9449b0d0cdd4c173e48487f02a0b0903a1dd3c1a8e00702e7f3d994c1931690aa4570b60398a89524232997469643
                else
                  0x11b516d60dcf574807cf8a26152f352d0a4c115bf4dea8879c3e6199e9a4bc8283c2182f628e062921aa24b9182b25e04ad20444e60a5416075669de3bbaf648d3119f5616dbad5d7672e1750af3cde217697b0683bea3c158f73028fa5a93a0bc736952e22b47cc690ae30c0916f1003208823f075aeee09423c1b4e4fb75081b86a8452f14599fa55257c02183ab6f67be09c98219b841e5d7a16187b7389e16e008a1a877ab4bb6989d454b581dd2b78f15ed206a735b74c3ab7ecb7a49dcc60c56bfa3611b28ba04db635de3060bb9953d895912898e89eeede9ec9a33563cdd61189816163dddde4c57cfdba4090705982da35c521b52bb22fca37b3c4a6624654151806157
              else
                if c < 6 then
                  0xb91d0cd745266b55e15f76b27e23ce6a50e1b1c22e31a8afdb10802414b92652bcb66742ab0c1ebe3d7a00c082b44801c6d7fb7425d71a12e97dc6a3ef4192c90221156bad655ae6594c2d9abbe4174b952210a5926ab0e0f8327cdd86ad5ad43db71a16631879150dce558811ce0b4535ede1869edd8923083efba782af98ab8ebf8e423fc01aa21bd58889b259bc6c824418d3b12b595807f2fc6ebe2a79a6eb0669aa967ac3ae2387893a2c003f191f0d4edc42249d98f3d179135342ae014ad1dcd37f33912e0a78fd2b1e256cc54357d80d314b63d74e21b762ae5a999d4c9b24933af82a856b7ac53b727cced182486742e5d63a2a89794eb6f2a1157934dc4541460d0d46
                else
                  0x245fbbad55c2f24fbacaee664d61244e7b6c97599a0e4694ab343d5d783914e2d25ec574692f5d2c42cca0d4adce6837b34e4eb74a810f7ba008ca1a6586a901524cd74e48def0d50d3800d13b16aba7c5c50cb26d8f4eddb9e9cc52187b84fc18e90ba89900c19105430523165e9005408e0fe0bd1f5c1eb0b18f222cee392fbc2a7b0bd645f8a68a2ecb22645cf32126d5b6538b87839e3b7878fece86e7d2841eeeb6134a2e46a2c82b6e8855798b0b96dfbd8ec9e588a47c23001d55e719f80ea6414d09d831f02fc398d3e059616e8b417ecd82879ae51e96488f5c189d6d54d8c43968036a6260519b6569e5f077c69e8192bec2d638cb5b08d9492eda71b3e80cc8352e7
          else
            if b < 2 then
              if c < 3 then
                if c < 1 then
                  0xb398e97e49b6d187b39e62325d824d338e837ea41f99e9b7e2135ec940b80254886a94540d3c651015100491b7679289e84de69454126107f636938730f401105c8fb2a6cdd6acdf3924a4da13d82441a0b22a8220ce1109de2a42acebdb2463518ecc788027f232927e2b5573946199654b8e4aae82237a84610eb58b42671205f0368612dda8e5aa5e40737b3ba17c2cb11582c67b6ef26bcd20b30e8102934ee88e633bc7837370d955922b5903b4e0c007c8cfb487174e7029e34a5d87e3d5787403976b4099e8ac49866f9563d0d2c199b58dad1dd6a474707d7a5ea80e62cc6769093154deabc37af22778ba58e8764c954e5942bb9b15cdd56747905ddece4e4a74457464
                else
                  if c < 2 then
                    0x573cc7f74537c3195e749d978ed778028742695c599cef811031b671c47b2ced1beef06e98bb18719bc7c6a21c4d9f67d194778c9e94fa6c322c5d8defc82bee69a05c6bb5167475e3d0d3e455da4a794b5a74b212392a35b5a7a1a6622b910bbaf17d70bec03b0de2fb3574b7edf5d73a2d98bd5caa581ba2077d870c8138eda2d391dcd7e870a42de8bbce3c751433f04fc5de40997308f9a2e0a4cb8463a1e659b1a5f1f9d1515ce128758d7d21123d00e88819ca2985ebc231d72549d83e740f9313d132c060b9fa8c1b678e8c973a61b88fc6b16ab8d3529b245d9e7b8e29dec686cca8894fc967e973ce6d270a853b57684e7e5e94c1e02932df7299033d1a13b06269561
                  else
                    0x72e5f9149dc229469a6ad15e79153cc2941f9e3e42d67f27aba712513e0090648aaaa2f7ce847235dbd9cd4a4a1a670fea67219d2b071ef7db4d5395f0bf2b5505b7843f0e6ab587074cefca02435a9a08f30ad51a0e14858556cfab6a389b81371b15377eab8f9ca6d96f1eb89dd3af909be7700f7e53ee45cc63b3c2dfab3c223f234276f017a5a4c3b8e4d7d8e7613b2885a9582fcb8c38c5f4950d43333ce2cd1989e20e475915ea2a6ac5c805c5bb94ebac297e439a4849846dd8def76c80495317b1de5e26684f27a89265076553f1ca0ccf7722c5bcd12b45810b7c3ee72ad0e22a2e96286eed04a3e462773622cc1fe56a0547b3c2cdd784507ab7c5bdb712aba24e47f7
              else
                if c < 4 then
                  0x77b15bb4b6f62d6894ef0321db23213f8a464085ec579160603b0cef104b81d9d19602a7d809eaa1b6b974f5e5903c6d54165e0eb778b6ab471f3171dd668c55c3a3b4f914c14b9a337bad8991125e12f951137472a3c811e61c1340e47059eeb8b7bb797bbc5a7b5b3b2b1f724710d168328b81afdc18dc04e56a0124cdef411e042d0c02a44a21998d756cd2dceb2df21b4150a2a498345a1919ebdd9ed671a35c51e2baac48e17c9440bc01078dceb2f08ddf3480cf6f593514e6ac3ec08cb08063799d1e115cd1c04bf9a86eaa199aec854365822ef6c40ceaa5f31b1ba537d9459e4c3075265734db4ba7c8d437acf2617891c2370bbad0ecfa4f9418e0dca21b866ba66ddf
                else
                  if c < 5 then
                    0xd8d41c66deef821bda02368a6b0a4a6ee0bbb7915d6f10a84805ac0b5f301ac64181fce71376311d5a4f206339665adabe4705d16b1da5c458ba1e81c023c04729bc6aa63096a84135e882bb12170ed156074505bf171ce36ccaa4dc405865a4c879e5ed8c0c594be7054752f0da1fd92b664e5e10c7798aa5e4d8598aeda1fd853faea621968e72d9c96214d1c5941a1616d847741ebd3be908c54ef2e02bd51b70e266a0c6c1f431cd17c51e7164cc74a3a7aea86870a74d73d2e0902b45a5d972ce3382ca2c804360ec2250425ab0c178701a30bdb4607806c900e863ce53faa4e50cedc36c4642e6ab00e9e8000ec4423521bf177db154a3a1fa9f4d448ebc30c01b192078f1
                  else
                    0x77c4b952bee356f7824e78e29e64821e35a0d991188129893b75dd7af2cb99c0e742ee2138b689c4c55d91d402a3b73a7c592ff29dc39d20e85803d892a4cc2af3e2b4f164b5d0e3835cf47e41470568e43fcdda7d67cb02ee8ee1dee7506cea9e5bb44d025689b4e6b3c1e9de04a60c5b6d1a2021300795a3ae0a0e34084656162cb707ef991cb893ebe5d332b2c6e2218f14df724c3852475397b9854e674b2d1b0d8f22c1496439d84f77ba5550f9ddacdb68ef5a7bedbd73676578cb310057ce3550d175bf66c2107dc019958e759cd90f6945b13a830f08240b38f2ee9ad26d5c8548c7da3d49215b7284bde429ae88d9c201e46b362eec69234b0e024b99dec641b525461f
            else
              if c < 2 then
                if c < 1 then
                  0x25a6444402ac738f5797bf9154b0f40363454a6cc66617592fc8b799953e90965562c3b8ace9259eb66afb9a7839db1b8d1dcef630cba69ec781817acaa6082f9af0a7485ba6e9d5044a668b30008b4e9a84b207dec79ef3c999032ba780898031a27f21da0e13dcfd33d8abccebb14f4020b8941e87a076080e939598db9ed8bae9a80e060209d09fb6c11bcb5eb8bcb4f2b3f26805b1e089782a85a34489298cb6d14e4069c3088c67a7b15daa477c5a3ac387b48e5e2922aa48b632a11c55460e34850b964d5171f0676eed62bb0f9cd5c1dcc6f4c1c55184f3a7beaa642100a5e7607b48547765f9b10bccac3fce8d8402b45cc8c938ee678d421f383b49d896ead1b80dd30
                else
                  0x5f29f827c411635ab02b07012d4080e51f5e8c7b964b0329558d964a791c5449b1c8199df5428e0f69dbc7178868deb79d4b4de11639fb4a850e55cd1d49e891a2fdc05a57666931a94db855d8b39bae078b2ece936444cf474393803998c0c469b20a17e4cd85d73ba6d999fa909bf84eb4952e0a746ce1ce0532f4395067a66e2e0d2aa776eeae4f77f7cc8c5ec436b14e89a2af2808d5e9c5614a9c19d2b405e44f8e0821c0625a03cdcec321ae2a82d010e99e892c0138b5b6703dc5a9289b0b873a832deea61b00c81481d30dc4f0bd1db1dcf02a75812342785d8a0fa08790e319148d1b72e00a0abc36859c269900f6afce6954ce17b1c38ee09bbde555751aa934a3918
              else
                if c < 3 then
                  0x115285e5596198ea77aa9b7b3c7c5b561490545a46e659fa1795524e84287ec66e5e82b920eb26b0d3b552eab5006e22ce7f2a9a63a3d04a7c79d9844f95bbb61ad5115b10a13d1ae5486db5c5cca357873530751688464c8d4c0d5324a241059c35ec3d38647b00e9de5aa14c933b19ca66dfa5ad6e2e27b270e6690659414bbabd46854f9090db436722bd502423281a0966d240abd02f2147a8c05a4b720d197259684441fe9e2503ededfb20b79aa022f804505247d6a28642938bd07082850aca799267615775e79f082cd63921cbad6675b33471576072439100df2ba2565db18b1042c56804cc03345c034ec1564a564832764dc6d6a9727cd54e1481513c15837b4b9a9a
                else
                  if c < 4 then
                    0x4d286374a3255cf68723c859e76bd05bc52e43842c85da5ba0b0326bab51ade91a5abcd0c720020b2bac73523c5d4210a00cd3de77354275e27a72344e3ae4afa99fb2f404e3cdc692e6afa5eeeaecf594d638263b0987b863049b9308da62d24617e52da808c94cdaeb2e19339bd759c8eda76bdfdeb380c561166f0c0acc61382cc686cda4fbb0c8fb31174359e2e998258641281699134b231313c8b7330076c25906a648f3f5873b1c01f5ab3df956ad8c407450385ac5a09e0ad4606cd5b52002519f09541b11f17a41c5ca9b7d816982adcb10b3561afec078ad974c650144e3221da19810f59d54fcddd9190135c7990c56f570b193adc5e2939b4661cbc2bc9a28a22d1b
                  else
                    0xaea8dab1069e0623aa362947b98de8c84eb8e0665cdd2daa95f479cea5deaf19673d1cfca7858f3dcb5756b232acdac925591424960dce9f143d69d895e0caa8a3746fcc09084de6e631284c4bd45b480615fcf0ee9a86891612c59385473da041ee0c3eabfc990a64ccc44308a428a229f2083e938cfe343324f67cab710e4bd7ae34c10c4d03c50531f1c1e22c994d8ce05d8207f00a6010cc68f6168231070eb466b78c55a633acdb7318385ebfbd5e57cbfbb606af07c60e0305aea7aeb80b810f0ac752101efbe13b05d69ae0f2ae5bf3099abe8ea1c38b29883bbc7d2539cdc9e9a5de926ca8cbc8065e611226efcc1f0a784144ee41dea679c6c40825cb88aa93c5c43dc0
        else
          if b < 5 then
            if b < 4 then
              if c < 2 then
                if c < 1 then
                  0xdcbaa35b30835ee3ec60cd815a3a57bd1889517b3b7a3d29db028461c1d333527b3c609585b326a43b76068710ee8bf83780f48b04e06fb930d49781cd7beb5d23dc3f235f80964550cb802b360c5d77deaec86ab8c4e071c7250c4c7521b1accc87f6ed732d916444eeed06076ba28efe591b567a41e52773b56277b1129ea775884337f24553299d286d4ed7a98b2f4681af5cd1c68121462b57776e68a10e6c8920e9a818d99101660680f05b81ec8f6d3351e73706def95f9e290c443a948212d415a9789f8a445dcd6c642d8291cb92a6edafb2a26332f093373111e5b1969a64a6a904ed0542dfa4d7afb4c021d5b9c5186123ad68ec4c3b2687bf0651bbe24784a781730a
                else
                  0xdfb17a18592e0af4642c489c203b997ca8f85c5c5fa030a2d93ca2ba361552dd55e324fb6ad7c093becf601361249d76c486377efbc5a0cdc5b9ecd9c22631dc4664c0b409bfbcc693451d8ba4b695e532dc67ee05bbc460a7c41d653675d89b9677ed75ae481239ee1d68d40f6ba580d6c83d4e59a45b2761fdb8b4732b6dbf1d2a01ebde7adfa1b210180624a24d5b0e2a510d2512213201da58e8d49e0fd80d0337569e4e34987933bbbb8c57cc27501939c966091621d8a1d8f80c8dcf0dbdb5bc18b59885d602a78af3e655e6bd53e7122392878a3474953b281434b3929c853b87aa23b265442abe53656cdb6be0d992c4c2343842531d216bd2be1d8c88c3414d2373020e
              else
                if c < 3 then
                  0x9945c4554aac188110d9bd3114c909d9ab3aae31419713ee82182d1cc88a8b2600ef32d5d9e88c3e5615b85b2fb842816213df81740f2133f7aec0c0b913b1556a68f2159c8643390326d72476ef317b8e07ad77cb78151560e256796feed3d5a1c315aa1ec41dfe0e1252b45844d4344ce2829ac9650bef62a597be4a699caa445842607cb661497b20cac9ad30f0a483b74081e7ca8b8e68837ddcaca1e1ba705e930c9aee82adcca6961f5f18b76145c4dec486a72ad4303a4c5e81b46a102026f5787ec793970942c2c3c9637a8f632d603e06641eedc6c1384c70cb577d36a8544385d0825d1d02b5edb1bc13db0717885b408c68e9f28232727e9d537d61120329aaad217c
                else
                  0x2b7c369b444974fc34d792127d77d7cedd160c289c56663a1494b43308c8bc2b2fcba47197b8c08d2bb17a18ab582aa5257279677f229773ae2343c57049514f8d37c0907599fd81842dc614b6d65d53df2b094ad804689915cab0dbf40882384559eb11e58bc52562466f29d7888d831544e890b36c9e30714cb7de39887ba5a5c0eb0ae5b0cda60a9c4b6966a85cd4969236646e860e7ef31a9492d01bf370e92ce56a4d92f62a7c1a902bc6a07550044f5e8c3f23ba3e50619790b7952ef31ab70fb6f0e0b287b1e8d7ead8e0f0e0ccf4964a78b8aa202ce47ab2086b667509a91631c0fe5486ecef1ea8d7cb64f65067aec29df17f389e167c5b6fb709096031f012db65665c
            else
              if c < 1 then
                0xd52d8d9d56764ea5c374002f57b7a9e63c00e3af3b446f01069ec21202f0677515d09d034f2a288b5128499f35b476eddbc1e78728eec2b403bd42ee1140b103461cdbcec9a8b69858ac88c6bd8598d2f2e1c2c66e3454f16286be70c701d544801103938c902fab37391e8565e2ec215efacf7c1d236892c38418005847eac9f1c60823c85ceb187728edc52405a0d306a368ef9b514ed59762f134d72c6610eeae726d74407bb6e39e5f2d7f217fb2b379c0ba0ef59614165e9fb1174445c7dd313a78cd8b875458178acca8557c571ac3623c70ecccd28771dc6e1022049d2b2d47ea6461d7d7320ca8ec3b49962f475301be0d3cb20de0ac79ce9653d3c72f00d19b2fee65d2
              else
                if c < 2 then
                  0x9a1df82038939b234eb19f0cb5cbf231a7f7eeb6b33e78e0b07a79706ab6e5f2490c29193db99226935340b6b8dcdbd7d14e183f11da2e75652ad61d7ee1138302d5eacd721c0a1024d4cfd5e9554d4556ce7e475e9c5065a4c94a79975d7d91b4b41ddd0b602e165feb03c65f13d1e992f4ac24527695dc6ea78b38ac47073899309b58ef03ded346ae500d2dc2e28893b0a93af820994dea15801f2242d5b0c9ad2de241e56bcdaaf1a4d0dca9ba8d0caa75201c8e1d8952c019d1208b7befb8fa1a356ccb379a1141f5926886c3586755ea07b560506adb37b8e30d924e5171b57b8893baca4f69f14c05c97a6d5309d1375ad89eb577363bb7a6654c0a943ae2346dca9cc8ab
                else
                  0xcd8762bc3b2e7ec6a8c9e6b75910bac8bf016108ccbab0e37c3a30cb1c0ad8c3ca45aec733ad40897eda9515cc4b55ca1d42e1f2bca41a59c949faf01a7056c7b15c80e149dc22cd4651ae5f04e58ac3e803a8a52bc3d154ccfb53575d13251e9b52194ce7e04f9c916704b279bb86e58e772e191d9f0886d80b04be900b463ee6186849d1ef1b3c59c2e30f3ccd2bdc798041d98c449c18aa99d8ba253da7e1e5c432a5cd5380a3e4935dd1489de527323f2829c267c01e22c5043c062f7b666eab687b9a2257bd12eddd9036d21170c2b1a2144e9c82e43e289a66db2d8cb9b70bba24af7cb3931f396ad178a0db409b0d0ba96a692d5b67d1846793ad3425d69e601585cce205
          else
            if b < 6 then
              if c < 1 then
                0xa63af175c6fba547bc627151566b53c5ea88c6422b276c5b81e8156cdacce14872d5a0a226adcdeb76a7454380290b1762bc97aad49244334aa9dc33031c784ce7c21c8b54b79e22ae9a2598b488926c53c50e5abba34e78ad989ce8e0a2929916f4134eaeeb22536f91655fea3240549a9e0c9ec7ef0298eec5410c396a1a7c7982348e9ac4fba9380ede483154cf32cc41119789928b556c0c6a2e78d2011a4870a0ccf0b0f6f667b4ae8e05d7969ab84b492faaf6572487cc041f3a0b232bae40544b21e2060501d49bbc88776dd537e2a9965d3002784f309bd03253e8ab483f62cbba1ac81aa944aa890858363b97a9e38b94b74a760c7b12acea869ee90416273c8285b451
              else
                0x5a1ae09b5cb4c5b6b515689d9a2b9eb536861da2cc42e6029dd008adde7c35a6189cba12de3c5ec519dbb75da0ea255078c98cbf5493e59e3b40d90f0a614b71a7997641cde293f8b8b34c6190af5a0585b5be1218a6377a63efe5b86ba42deb42b9b4df2e0268e8ee4cc8b74974d5ec71ba0d13aec0152f302f2ed7a69673a046bd3114c109fbe4b250e19d95f0c573b001a3f2b21397609528cd6f3a232787b22eb1c30aba9e954adcb249e54c868cc74d67356eb43348936832919ef2a59f1a51ee2456f3dfb24c7a75202e3d9299bbd445904a96c0b2312b4ed4c2fa4cd77715b691565c18cd42088b1a4f88ee1940e7626f4580481be231422d98c24e30d9b0a5402c24eede
            else
              0x9d27a829c824ccf2de95d50cdb4a26cd32852f8b88713795d259e024638b10e50764106a074600225b35e5414816c84ea779ef34b0d75addfa861017d551838e04d32569139335031e204e1e4ba9c8f944069655b474eba13a1eaf8d847b27768b2d81d74aaa709170b9db4da9d9574d02f96bbd7795e5d8d3461dda8f25d99b88d507b0167c5c66c65878b80250fbb10e5012353f07e4939bf321de91c6ea568044c8e4ac36861e3ca04877079d380209d6d8e988a76736a5b00407d5f3c648b6d31ea2933cd60686cb53e7d62af5503e1e3d5b7671b1b8bb5ed26168938bb6baa555747412b3aa590bbd2ac66b340398d7c41fb311e98ee4261410dd2c650b1ef9d2bacf9de8e7
      else
        if a < 20 then
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0xd01256aa71f228b5e749f29da9537881e57a7a70f9e7bc5547683ccd02462a494592d461ec2f0fb513543c0c4b544738a2f262697134e4195acd4b0350fee8b5aa84ab882030ae196a32373c0c63da02ad07b6870c44cd1b597a7b026b4028dfd4501c3a7e94938c38c23268f21ee965c86a01639f9f5723678d05a54095bfb64b8a6859748c3b41844bab489a341efbadc61f203bf82eb3143e2dc1a6d6b61490db775228ab915587048f26b6567373f30ef8479d10a950f25fa211003c91890c63531d4df9417726129e1ee0e2b2b639ee9ebaea90d34c41086f44b874adfac5d830242d2a8c6e176b6d08586cb49014dafcb66865ca1464e5e237eb6946765c29af982536905e
                else
                  if c < 2 then
                    0x9cdb034aa19f671e1fb391db71c3f561cc1c76b74157b3bc869004bf0033e1c9509c9b38da4c24cfbdb1001a4903a16c02e1a1e9d4e340e36e45c76c193dd02ce4336fb8d50852f5a2c86b4a2056d138082ebd814328ef18521ced9524105072a906fbc6fb1c7a240c081779d97a551f03045ea505580082a27d789fcedb67b6a058cd76c38072a3842355652085b50b3a6966b76b81d1340d29b4a975a0a017919f91c985d06709d9a138d2fcf68d29e05c7b426d000c74c600a15a9ff2192fc0a97a4ad9b60f7729f0f96fe49114646a661124f224d1cd7ee27abefe267e451c2d099c5a6b62537d106751f36db736529a15beb4086a1e58e2d30422fd764abc713f19f07851d8
                  else
                    0xec5ccc805b7488d8dea0ca717349984f62b47035cdc746431375ed7e25503cbecd7bb45f8ece9b4762ea28d3b85eac201a63d14de4455d1b31baf212226921c2925e153152c61bcf41828391bdd191c7d841a72b4cd3a1d02bf8041064c461acd4bc8f94ec52bc66235925d7ab84e93d28f93b81aa0d5be0b81dc96942700e89542ebe903826dde31ef8a4aaa4f28986d576cd54c1f8ab096573c62190a7acc61dd9cb1bec9c89191a8332b6b3eb5d8ba66392b238e815b5ad2d2482a44ef908c8eda97981bb06bf3ae61ba8d47180458d42cd3095e404763e36b3d4010bb02022e148d75f33244d8778b23edcb0f240ad87cf884d0d394bdd7e9cfc6302dcbb9d2956c3aa19faba
              else
                if c < 4 then
                  0xdd792aca5ab3f35ce78ba1e4afc5b28b603705c2137e170dcb80186535bb1e3896e107f6d435a4ac052176a628ddb5099112c1c460505f6605ac4c8fbe8a687626c878493a8545550b7275a6778c4a449de320825a6569bc0168d5d7e5e43c6ab35b57e08ed71b06e99d4c97ec1e55ec6c3a46a0fc569894af8164422e3bc8377be203cb1d4d8c39fa06f2493b337d4079a86a3d217283a1cf633cb210287964be53d0ea4f9e1c4a58ac42be3c5646a2c87b7d6291680010ce124105e307a7134f1530d344e678b2c0039054392d52a9df0e8c9ba4efc3313951dc24842ced40c44828e0845edbbcdc490c540cb05b96a814bc4094868458571b2eb32fb1f7849711d8f02b0b2e75
                else
                  if c < 5 then
                    0x18dd156d3e8a988b01d3355b4861f814bc2b66ad4fa81cccacf6b7ab29667d3b9e98f70cb43c200a4ca6a792a300616372f55d505c9232f0cdcca13556584e324ca21b999fdc4b80558c413a4108c633603e757ab0304f23c1261fb71375de860672859762ee4237c651fa5ad5411b573a0c6a275f65789f928463dbbb0c23b0f2de4b8b821d12a25e8c5df0bc8e1f266d22b444cb73470abbc195fb7f68114364bbd76cc4b3cbb14aed009f18768b6618837f35318cb07486a01977b811399b2e29a60839b4ccb146e3c6403d7aeca40d4956fda588d3f3ed40f6cd83ce2879c09a445d3cb79bd2df0cbaec8d0452ea681ae52f5636f169339e56247d096e024b1e9d55a841c88a
                  else
                    0x8d422608f38d1f50207c80fbcd58f0272d77626e1e6bbcd09815835ab3584f1c483c5421d0921c35003b7fb9e533ce9a9c96393a3ba99baa1bdf45fb4065d09ca8f17a07ab7b040792f038346af4402b6f206969a10a3b7c06555129344466e628fedf9429d2f3b5cf6e15cc500b79bb84d14377683af095c77d23048ef8cf595ca864d98a3a4037b6c561a81ed1bc960e0cb4c42e4e5b685a4a6f0f5e1042ba90fc838e50ab9889997bdfce49f5ad4225ad1eb570ff115189aabb726f4f3729f1d1ea3592a7650b7c1c1d237bcb645c3029d5251af1819984c3bc6b451ef0e340f20d818f431502258db1addedc96a1200e8903c15432711e6cbf39b8a0225d250af0998d103501
            else
              if b < 2 then
                if c < 2 then
                  if c < 1 then
                    0x49eefa45875c98036a9f1f1741c7a67dd9ab63975bf113c1ed4b9cd4fe4c1ed738190e2200cab1462dcc0ad8842ad726e5d7c18d774ee6c01c22e2ce0c9370d103a0d77cebb43eb7e1a035b4a5ce942d0993a8cbc83b29a1b4971d628b513620b84985d43deb1837515e84ab72129c7b37e285bd0f1e26f9b91050a681562c7afccdcab90dd16661cadcd025b111b012f16c06377f173d198a5d1be9457c57782de252331252d5229e2c47200c5e3adec4da5294d6f762b2c695742a11c8c72e22bdfc5e8c27dcc7ee9b93fc6a6dc3c25604e685db5eb0dab67227ad16f2d786d5ed977c504c9642833b74b62cd2739c4927603252bba5ad0adbcd1b6a2eb8d2b1252b7a582f715a
                  else
                    0x936e353880b121ce6f0d4cd24dedfb7d4d1535426180b22ca2bd978ac5d9ced5969f6597d075b82d47ec5b72bbc5c39c2531a349b9cd9fbc9c86420d45359fa08933ee4a6d2accde5b784405599a70e6d12b3a1e2de4387a078de59892e6f48f1907b5e9716c571cbc4cb08eead42c596d43c7c25120171f053317828394c4d7e55cde5d5680eecc2e383092ef7070a6f08ae2de9deb726923545969ddd94f48e676065364e048acd8ea72e9bdbbd54e488b155612ab86a1c9a33e3448a31b2931d987b298509ad4020ae40fb5fa09d2ecd9622c84b008cddc296bc993854b7884f3274a9416dd2d77d79a621fe19ef2a85dac4e8f03dd097c0835adf2dc81bacc38b4811badf65a
                else
                  if c < 3 then
                    0xc5b9c8d932db4298af139e37261c4e52285434417846981ba48de1b568480fb58c1fceb731d02d7b23165485ea82139076d3e739b42f4c4c7b214a83c169853cfa6a4fc9bac431f5b6c05de84ef40f4ef97b6f341d67a09db6b32b24e9ac4c8ec4f3ac91ccb85c1d13b579ba3e3254dbaddaccd40a528254b18ace710429e6c3167ce5d136380d972eb6881684bb30976e9cc0cb3687db65788eeb644d6972a5da5514130381da9d38dae3ca274f1374f87cf15e946e64e39a5bd21275ac7578efc685d08c5a03a932f071e5124a4b14f00b68341738dec810bb086f0a47408de16c36eec6dcbaac92642df62e46f921c98744b892dbd23d039eb39609a5ad60110de1a90be26b34
                  else
                    if c < 4 then
                      0x595baa7946d0eef24633be8c8cdc4898120c1560915400b33fac3574eb936872e7880afa12f89d67a60f4ed4a496a3dbe80c9fd49dbc4637d943436878b1963c5bb157c414780d82857d8995a3cfbc771c04f0a7c66b0985a4688d8c0c28230f93c9dd940b12f31e7502cca5a604f627b14ec9522f7ebc8e4e0315bcd603da7c764640acaa0d3a741e804d5769c988dab8bc49649ab2522664844ad5d03173144b2374eb0a6f87dce7836319aead835977e84ca6706f3ba9130242e3813ab1d6470da43ee61b67499022fe7804d233298c4c4b400d225974692d2300f0e3c18c60612e44125a4037ac2fbda28a2abe414397a0ce0ca8e014fa04537a3b05a8d5793cc0e631371e64
                    else
                      0x4051c24d86e31a68c5a904f62b74a6bd5d7663758d602980d19243e4761598a6a1b4f32142988a6d1f346c1bfa0109cbd79c7bf0b9895aad253cb085b9aee776ae466e028111ed882d067499dbdc52544007c0d66498e02ee0b605baf308d29b0a3a6a7e8059d2b0938141db5d5dbae088cb8fcee0a349b0c41c6b188a6aa3ce14d4c329d8e49568270b130d00c33b8472a86c852134a85d058261ecd2426de49ccdd79b93881902c5324e1cf8485cb76f5cc343732371361937de93f8078316197507361b8ae73c8c5af6176d02e5f37bc515fcce8e7b24121f36a61919b95964633e5721cdfb7d2ef1dfa0873aa6d8a76e2174693be73ab9651e84d87d45d0b147091a170ca196
              else
                if c < 2 then
                  if c < 1 then
                    0x3472f1242b540c93797e4b94c9d4ae4781a6db063421bd16dd9d2705a96f8666c4b5bc7413c0948645b5d5d2d065442592f03226a7e1c0ae9f3d6c374020e5476a8586469946416e95d2947a85c0156466d4c534eaaca862f700bab6642b3edc05d761b4be22189f1d23b8aa769e8d25f22b70746670ae85a126e8e7aeaa3f864f0599b972082433733c92804735428fa4fd6990d48b23372ae4e4487e2d7c14ca8d94e855894bf929f1c76a85ce95415c848263c036c2d8825d529841ce8445d4d651bc285a3b84f065ed6b78fc48daa554f2385fa9112adce6a7ce27e371d18a00eaa9acb06bd5761f74cde30c5291444752e218ea0e413c0a83ce7f6cb3eda996ef68f6a60da1
                  else
                    0xb0d51e155d14688486d19d37a4270bccbaabdb9d2af079d814770f5eb2ce1776bb8139a571e74c932682a299aae63706e49f158288cab932f4a198a4c1d8e83af092319729cdc1ac5e64b1d3ae458b7e44a405a0d74be7b55b8153677342983965d5e7b9041e6fb6c3ed0306c169132ea33ba5ccb5cd3abb7d4c6e6cb9a8520ee8830c0d01e7e118796194a0d81311136c3127edc2b68554b5b96b54e8eaf51aa30070f9994d9b831b84a6f17b504ede8fc122439ef9e5a0eddb11a9a4837ad164672f58cd2de835bbbecc0e0f71554620d6773287c511194f007295c9f05dfbaee6f51766900b61e49f147bb13a059a476af35b48d5b1b6bcbeeb58a8e5ad8a3d86d91506e5d2aa
                else
                  if c < 3 then
                    0xa32d217186226cf1c8e0b4b7cd9d94d178545ab382de34c17895ca727219966ca20dea8ea35e5510a9c6098df151d1a78f1c268144257134d8f1af01590635a10d851a2e3b5317a6d09170a4a934619c93c4d2651ed089609ee5c79105620d3bd27159e6b9661665d81df22fa4ad71d3c0c09a0d4bece72a56a7c896d9894d6de64b7b0a48d64247332f65d2afdd7aaa1e2e37076e6f10049d63764d231ea86f3ca5c3b4ec5e4179de72b028348b2ad896bd7332b6bc69bf1ab68cbd0c5d08abe9a29cf00b3b78b2dd72dec706590413cb916622827ae6f9b2bf3c4dfb15932206eb789bbec344beede4f00cc110ad9445f5d76a30f408d1a68da8b9000dde795703208886a61546
                  else
                    0xe690252915b7c43b5c0174fa1ba1554a43d2d5a43372eba9e492970dada02edbe9d9cbb513a2eb75d090e9bc2d6833ee15b5bce45488257379b560f32133c5c4ca83742ca1e308c194e68dd1d522a999b94086f36612c0b9aad3513926c08ae04b85178c3da4371ceaec39c12e775123580bea0133c2b7761786662619a40a82e570da2b940ba7ac575aed114402dbac04cb4f14fdd1f25ab9d4aa77619e89f08bcdab520981e534b35343368e935edc154d610d648a4440885b5466aa1847aa6d68e7c4065644c9ade219499b6a18511190254021c6f57cbdef01b8d9c1611932e2a2edcdb885a98317ec0b465ee9791fc3bc5ec3b1c5ec91644cb0582c684f049935d784f235ea
          else
            if b < 4 then
              if c < 1 then
                0x507c22b144402b0587ac01766ec4cb0008db5dd3c76b55f6e88b9526ce2b0a74c91e0a564c31a04335e8bae6c3ab9c29dc7c20449996a840ae808b5e31e9c724488eab918a4af45b1877810e20b6df127ad2de97c6d7c9ea929c48712c3e7ca323b16bd60a76f293cdc186fb32f551af11d318b9df239b35301b9fac753c3f271520fa29486767002b4a1d18813a5a8c997d70bb416f945da6d9de8954dea9af17d1b065345a71d9b0b2c8350662d842efb621153991f6c6e69215f53b4453faaa0ec1ee04ef78cafa05ded5c61b662dc050288aebaf79ee3b19926d4f1e2c40ac4b2d307231dfacd8e868bd4a49c8688d5077876f1184c2af2c1640357200004d738fa9a1c1dcce
              else
                if c < 2 then
                  0x4df2fcda59950d366d936476d050420c9643a508b4af3761bd201940faa7dcdd5a419567e0a0150b1446cf95780efda90e0d3ae65dccd91b603503f42eb4f63f27cf2122b3e5ace1f330d6ca3f30502a97a5266ac49f08ab858021c5b32822a01422d729ec60bf70a9b45db196285c054269c4141215809f4591ebd393fb3719d5b25ed48a0c5202f80e6c3718dcff0a31c221ac35d5d99c071b7e8d879d0bce7636ddebcd4c40739999528ca9408c77f0021186f2d71ad6db6d8a2390092f376dcb0e8d4dab7e19782f80077eb2e0967f05c92b6496b26d175b19a8bbac9894661e669653158b3b3c4dd78d520931549d1cabf33c61ef78cfd59b05d9a2ad0c644e1c161069ee94
                else
                  0x86b78cdacb17730da1b1d0c10041a0d4262490187bb11e307caa40242c52349cf261565ddf17b14c5980b326bbaab3ce1546e8d8936144e689ae6d11ef13d9dc40bc39610725a81d0d5d6b68ba4d1279c44ccc4aec6a5c64d4195cfe88bdee312d3d52a81ca119ae83012c39d8361789529cc464315f972a60d15f0671a3cd258491e77a0682b672854fe9385cd4fc2fa6ea2ee46ca81950172a6897bcbdb23ca371965b2ba5f5f87845c4e35372e45ddd31a991e0a2c2630a7af2db413f815c7c5e87a38b719eb89c6d19b79d98ede74aad547c365c0c9a1ac85c8cadd9b066863c8e23452dc9342a605784a8df8061e634cdecda939e9b5e2064d91e97e891f31ff33655d90a51
            else
              if b < 5 then
                if c < 1 then
                  0x1773226197e549163849a24b6508e455cd38df73f332e008344cc82781a122e4d93f31bb858b1f041669c3564ef070e51a918aee02584f67396ac8ca282d89bf75286eeb96398371b8ee79e357741f3908324ae3bcbb5e7c658176586d377585195751abb8cf4c0610940ba42b402142f02ccfb46666b20ce7082a576c77ea11d05c7d21d2020bb6baae06c34b2e11d72fceb2e30d9c6656b14c91519e02e2a875e89fac46ef785bea37abdce3386f90cf8b45f46d4ec42344ebe169801355365aca2538907c47acc0a2e4828d1e157865d04bc4439283257672f097218bb6cdaf3ee84c48451f0668905389e924faf037abc5c71299743ef87e4060c988b89aa687ddd3ac91cbf3
                else
                  0x2a4394cdeb2e3b9e1f495ea568cc19261e0b216dcb5ed6a72d533b0a3af8158ad535e545daba120994e35d8128aa6400410806931458ce9d70276ece2636563c143808379421bbb295a34499c03a0cfa5d37a8201037ab1ea0f63e7e546f755da06c90e4b2816c025922e664e6842946111cdcea64ae609a267173168873cf0d05017576ec2bae6dfd737e81379888e1de739d94f2b9a177153589bcc45d873f87ebeddd3baa7ec2cc10848eb0a94c5442a103cdd7c41fae52eb62e7bb94d06ad71eadaa0dda5319c7d93b66ab02dd5b33cc11a5a2b2d1b2376c99999c1fa392ec425358174d75f0fc81bda97b932542373d588c27e04dcc3229ba6be68c0555847189aa41396e96
              else
                0x165c492a15f281bbda58fa6e0b0ce912618786e91a10d26ed8e2d6f34840719ac8ba023922c165091d5e92e895da4d1de9a44e68543cc09b697296bb7b9928d483ce90a2d6d282661c47e766fe409c481dde404e070d5c5765ec3c9e13b9d6adc8d9671dd95d51a2a8091284932476844ee2732a2a03a755bbc775b1c225712d2321c617458d723d4bfb24897016ed3b9311805911a42dedfcc811cd4f1794c6a81e7d8c3b16dd630f0f00dc622336c35965a0a9edb4ddb287ac0f9ec2623710c9f0e5d1fd081f9dec0f156c961be6cd2623d87a4b7f115f1032d1bdcab43b88b5c25048691ac0db490bc28418ba7d0eb7bb19a5bc3784a949720b6d3838a5917cdef0f507cfcacb
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0xf166dd9a7e27637cb69c699e1c27e669c46f24345c8db714357e7c110dd7e166473374802225d6953941f0510758b2c97c89f786b439298d472a08d179f734a1f7d816e3ac314a0b6c56c0321af70a455d0e7985df834f91ca24717b9bc39e150b3ae5a80b53dda4ad6cba553548f666bb2e665c8b3abb9eec3e4ef1b3c8968a09c8415435156df261585da1525fb5c8a669ebd063b04cab11739dfcef67d43735e50294d8d1d8ddea7b27b5cce631e68312a338daec1c0a8493c968b0cb3af7b850340318c3886b2ee1c2f3ca8f2ad0821c7fadad9d2c13043a68784cf856136ce8dc0acf5a3060ea989cb32b460b7848ee64ee063bc2c5001eba07777bc23dd17c2a7406db0dc1
                else
                  0xdc9c45223bf27938d421301829175b864d50e64ae34927f17aee2391d42b53411c0b13c6437bb89de6ac99ab7081778801469e5ba70e5fa61f03121266e995ca6dc1a6dc5f93c7b23965b3b74d61db2805b9e3a089a480035de5683734a4f801581269d81a0f273cea84f4c3b72e1dcc5194df2ab9e16154ef04870c91d2d627fa55710160f404861f0fb6670d23557130094b03cd2fa511ccee51b2f128764cf6b819a23847c6bca87790ed003796b0a9ca3bf7c1fb8f6b44eb56fc3319a1947e5e7c63a996ba385fdc59f31a12e5b82efcd2fe9d58901aa65d7a656e3aca087a83846de1f4e8d2777a5081db0817443da64b9d0895ded830d962eb467aaad15320702c9e086dd8
              else
                if c < 3 then
                  0x8fc2574883f228fef14ea8d6a052b239906cbd0933d0791c526980c4788282f16e9af907cbcd191307b8cba4a0a57bae69f42898652b0eab6d6972dca2341c7b7d5eeccc0b74529be9f23a3ef66ee0eb01cfb911dae4f2c340a9ec4a499e40c8818ae4c928ae21ec5bd076ae9c8b75ddda00158aa21ca45f75dab3dda7ebbc7c14e387d65f59b7ac313083c170c880a9236641d926f40733727ee62c327b616e7e8db1e326ac844c477194c198589508d34f21af6ad7491c8731be9614d384128022f4566235b4bd3646c7e6e712e477bd30c02e795f13b43184c9758e81267d70a1c6e2652c2528c4d7d1522bbe22b3626b5cd1c5678dea08d9002f8cec8886225d26589394ce52
                else
                  if c < 4 then
                    0xd0384961f3611892deec74c3312a812e07448b51e2dd4cf1a8f701ccf68acb9627b1303b2501021ef9c35c44b9e26451dc9c2e6904c9a885b6e40971cb7195c838e7d0e1564334046b036f088e900d9dc77d815081bb5dc0a0241acb00b4879149f2c018855278e76f30978209a8cb1de884e020938904f50d2d05a0bba038f7820b6e04646aa27a9acbaed5e6ea2a9158655ebd99eb8c74cf2706527df545e9597cc3aace42cc9b1eaa986706ae4771b18207a51295cd30f24587ac870ce861a81d3a07b7122998cbd9a02241ca0845b44d46a29b4d341ec2f8153ba0eadcdcc176c6305cebc7b731ebb2b9359b6971a61adb6cc9b95e98edb144320477659ba15fd98ee5bda7f8
                  else
                    0x54b00d86a3922cd4a2c5bbf02fa8ceaab220390c259d08ccab202e12c673e1c7c8656112403e3b807ed10c77da00da1a8728f550b95a2dc2d2220108e653f29e959fc73c86cf43449c474e08edd06728d42e4cc2d923d88341ee3fa487b986f28e61a6e965092c6d54c5cb51175186951b9b8e61d2348f2798b98a1d87eabc25ef91039b7446af025e8b22f0a756cf3b3f8d943cc8474ab94539e2b83b2d6bb239e1f038b9c65c041a732e664ef00ea6b54b693070e3f31e02cd8511b1b73c1e25bc0e113bc159e5f0ab9d28ad5e5f9ace3bcc220f04e54c2c41c4d0ac260e82bcc9abb97cc66ee38cf092ab9f98cf0984369a513845d4254e167a22ef331594bd5b3de5d371b990
            else
              if c < 2 then
                if c < 1 then
                  0x45eecd11ba01910802411ad095a5e81a69ae96415234e3975e21b25d515fda88cd3e78cced78157f6a09233b1850698686480a9ca799828bcbdc951454f414bb95352c9980039dea569c8e7747ab1f2b2b9a8cde22571d9dac70445bed3d84b571b643caa60125529f8aea1de98db5a2638071345812b8d65059a596f420d987b0dee94df17605625497e526ed761271793c80b1b07a24ce211e25e6277a9eed1a46eaeca93dcd11df28497d31627a8e8eeed87b026600ddac0fa225d97336c0d1ccf4d99e670148074fbf27b3c82fce28cbd58c525952c6536dc2c979aaaf86065207c5901ae57ea3dd6c28700d65eb2eb2b96f618051e596acf439a291039c1077ce6272a5e298
                else
                  0x6180b8e20676b98932c5d8d2cad72e7cad6bcee49d6dfee0cbb80388acee8397c2772a21a1762c1ac73a6e015b6bc868d16c839bc816c5a29345c84035bb54db6c140c387bad357bead421c45557cb802366fb1b9997f6a460cd1040ec0960ea9da01c4892990a3d249cd13c5ee6594e03616861132e5699cf2cda5b5094c41c40515a15307a770cae60b1bd0a9710a48b2c5004b1f4562c2344d06b3a9a95d7604be3b7851a6d06e509fc1164dabdda744095eb3fcbd24994594891987ebbb90307359435aa4297cc0f94c9b9debab05bca6727580db8031bb86d5a3c01a329479aa25ae1b7dacf3d5b133e7b9b41dd7ce047ade4027696a1eafd752dbcebd6747162f6746ded77
              else
                if c < 3 then
                  0x7d80832157ef1f264b27c3bc8a6eee5edcf55100d8d365a338fea9e9894bf24965964714135041c27d45c5654e59bce2881a34acbb8e04bc46a725a90ac7d6c208fb79e984e3bb7b06a0b85622f3c6d37a6d96720e0027ad68c6078467d0cdf9ac7757e5c6ee8d7badbe4ac35b678c7a164bca61b71198714fcb56ac988c051f33bf76da63798c1252d02e23c43ebc802aa8465169d3c1d8668afec3ef1d18e0204c03958a8c4d0a8e0a374e804a3e79e3555336c0420fbac7ee156c25c06b3addd5bcd7776777cdd5184debd54566b60773910469add9d74eda6d3d616eded2bb7d374c47a2e44315f39c46593264ed98f50248067372ee4e2fb88bbcb0a6d1ba2e62fd8da755bb
                else
                  0xee13cb579b0ccf51969a775c40b9086809cc1b120daaf3d2aa62c5be11979368cc26a5a15073a52c21ae10bbea95001221f3e9895e8c265709539aba75149a7aa408c25e4f98727478b5f15ee87622a7073b6ea6c48bec9e7646b5d75088d682ad196a41028d4014dd50bd1df03735c3b118946e7be4e07a8c645575b134736c817c7eee4e16818fb6ee3e5f2991eae26b73f8d598ef14bce324727a44a4f770ec27cee449d80732121146773e9c7aae23233548da6111bf81b8dc1877b51c6143256b448a19ccfb7a17b64d1775d1c15547d4374cb318f9133c5bbfaa4ca479d80855c660204ec86dd9b57cd25460b65f743814ecd0d4a65f5781c09a3993b17a5d6842ad6bc1c8
          else
            if b < 3 then
              if c < 1 then
                0x5653cf6856d11cf9419aa2c55ea001dd51ecbc8a51d5f6622bb432f6d1d5523ba09d98e8a06eb3c46445a9720fbac9a553b36e934fcf1b1c489956dc3304572f3570b4d113a7a8113157ddb2fb074a8c9696473c77120b0ca45de695645e69a108515fcd9d82126033895818db5ad376b580b27c936e5aa46a4693b31f18c86c194a78612ea43c290c6e3e72b8ae1ba4c51cd71b050584f4d4f76515a28fbd4d88dd361baaeb9bb7bd2412e08fd1e6b42efc5c8cac8c3b60cd74753154516c812848523ea254d035d8a0334f40808d7902b685990f1867d0da9b84d0cc1cea4288f1a821e7b97535e9c70c341704870414e908654bdad49f80ace50e250b249971e6b89288d23b
              else
                if c < 2 then
                  0xf0d2eae0ee2746c26304e0d65a6e010e7d95d997ea78c6adad04d566e61c3facc127137c9394ec4e70e1789a3377222b31f504b4fb6c6861a6313a0a64f4fc3d1e838b12eead35cd0a74cc39946fec725eb96e91453c1ea232a39de3167550c43a77ea1b89b1f1cd9b56290b8e26ef43475a9fbee27a6752b07a687fc7525629c330fe935c6b491d1eabdf25cbe33311bcfcb081e6fb464c5225b1e97a19f44509c53b89004d3adc6a1042eabd07aadd0c1648eee20664b255e11c59a7663e12418d4ed91cb07985fc3cb4d819cdd160bc3abc111b957b720a954a7aa349a5036ba0f5e85050a9e5f93c5421cd499da5b2eccec181335a560a613f0f18a5fcd691f0a46d349a8ab4
                else
                  0xcd6e608b1725e5c9e8499df460766832d5831d95f966a6db72576fbf5c92b5a7b51d80cf07388ee875926e05ab4189b617b6a8eba26b6f0422ecb7dcbb815d62f478b0977c736799760bd4850e567493d2d047b7915a0282e4d1be16b0cdecc69af78c36f97316e9dc558a5b634153d9a7a5117c7302941078001a57b56f71e36fbce20d3d4b078857249c678269066ebd0ea58f440c227b3b19be382cf4cc51ec791da5a975eb24eb8c3943968fd6a7601a8c70d8c708652e16ac4e7709ce451114e2ca419f559f27c4b09e78cd434101f228a8e2bfbef13961b9df1de0033cf23fc3513ac3a98a5eb639f780a1e1e458aa663a18f77d086ce07a6de45d885e3543238253c81b64
            else
              if b < 4 then
                if c < 1 then
                  0xc85e13ae7dd50b6d170b45d473c3252b80190365e3a22311a8716a9e79f37bc878c4a1d58670b271f761e45a10c40ef3e9358dd147d268c6f612374eb4c8c94fa8d210b3d18b5b15c2fd64b4edf8dac4070b5e5f703511618c05e54b97b5e29c151b69d5b567baa770cd63dda80db31e0953b76c3950a35ff0d7cd9a7399d6f23cadcaa126f32dd029df4c47406f2113bf76c8c9d07bec0da24ea0545b082ddc0bcacc83b518a1ae8bc9c1a4c469e26b0e86459ec9bd26391a309b38570e35fb716eefbc8508ba11b20fa6a52c649709e083cee62bd846d38e1e6ac4eeb057b1f941751de3c2391132663d01e749cea61e8266e622b912f01a9642f236de67ebbb24834ec4af46e8
                else
                  0x4101ecd1a0d1976c2e51fbe61d86352c7b6a213a856a1b22653be24c42a8ce0a22ce23798695674f83979a72e13b3e0f8cc66a4eb9e0c96a58e6a4a2820b24d25f1dd3792d0e78df8bbdcc6c9b1f4ea4fc298c71da38284989f5ef41ea2ef84b9a78a641af02156cacb61d6cb5394e3d1503639e3814546d078dbb306c0ba23d6a75a608b88aa6ccab8b863dc73dfec8e1d20d7563330a3e2fde73868f7f094a1a6e8e3c52334d390d9b4d4755fa4c67dfd81aee291c6aa2c147cab487f36e65315dd57e6e4658cef069083be14075c841b9a9c5535f0950b6644d5e289639c556c4047bca5d9daedc57b6933a64a1b61734d5df526b0ed85004b3013b1ab21f42ee55727a7264d7
              else
                0xae643c2236f13c1918469d4259f1fbcefac7eea33b2eaaea97c7aa8088e7097ea836d90431968ad1d00a9612dc55ce9a3a065fdd6227e6644190fec36fa34ce35011897cba1cb91e13b0583d11bba09e7cea50b1351ecce088fab7720a0995a4645ac25afab153aea02ccac562cbc825d2885e5a9a8a7480d6c627f1acdd1ee6091ce480f277c0488c55ef598c73470dd44ea56c057bd5a11746fa1de9edf2514947ce9323cea7e22197f9bec1d591a4224f19672629033b538261917109b9783ecdf4ddfb60d7c5980318af64ca5524d996db340fb191a3e118afb97dc451a7579ad65b36b69692e57aacbe0969ae22ac215c2ef538900ddadc65f23285644d2b3a2da99d9e67c0
    else
      if a < 23 then
        if a < 22 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x350ce31aa1f857a6a2d49f143ad18e187af86d786610c4196d7b37debe0b17579bc1b7d820f42d3c6c5ce1a588b3640e8c879821c589b96048b322215f3e1296beba5438f275e198d3371a4ee6dab60ea2d8b88579ec7156a542215b30b6e2947371ca486ecdbdfcd4113e0503c71a4ebcb91334ccb02a1a0289031c5e75580078d8aa0fdf379b005cf7090e0509730449ddc3007ad72a1c3554c906e9e46f5e404a7f2b6e00c3dd45cb50507d125acb087afacacd02b709b443a883766d738ed86c63819c761ef38ff13c2c9f7c2d7c4018a9ce8bb0592d4e8e372df1f1616c3171d3389f98772e8c4358c3afc34c05ad55df5885e6ee0891beba5bc3c16ecf2770d96eda770263
                else
                  0xe9cc0308e213b206152255ca12d5007348dd0f25abd9716fd79608f21eea6dfd3acde06ff267b6b0c28eb1c30b66e93a69d67b033a0d490a268bbbeba903c149f7e208804917962d521c6a5021b820edab9f50ea0529edb16eef68e1a9307430696cebcfb62eb0b36d9e3ddb867c2d8e4e9d3c07c5bef35f3f80fac69e2a8ad8674caeb4d06e91da2cf7387bc019fe56939b6f63a7e2472e49d8eb0a6ea36a3fba8a7826600639f3bf46e6c447a5cb6ea2541b633e34020813c1f077632529ebd6f308253f0497a2cab9f4725d08c6030c520109e444e02d69265ecba74b0e2589d556a9a07dd8e998906fbbdcc7caaaa5134a4cae46d36b57da369f59b19515809963bbdedbaf14
              else
                if c < 3 then
                  0xec2440ac12c82e949a55822a9124d9e317d492a4803c0cf3c1ccb99ef6bc44e1da25b87bc52329139268068ba5f1e62d6ba13130502a1cd0d070810e812b0ac4d68c8f3ef5e6ed7abd9a6f00b3a56c372c071090d0888db5d48eded4b606fe560d17ea6c6171d0b7ce0c9ef7ec78d276f4a26bc15f6f40d85b82ee6d6ce5eab9695f4d26aa961c2654aa0ba6700ec5a415e3491d3ca691ce006491860caef5df8758945427e25558644c00c83c264e691244a63169814a2955e5c4cad27f4b025dbc671912deef0e7af2d7f7309ede53b44c25ed5ad059cb6e82513106df1551e6b8c9a3e91a9193302530a394d717538c9901b6d7256c619893b71f6d99e67eec00bb6cfa820559
                else
                  0x430cba109ce3174dfc6d0927257c0812ed9a2cf176d3253620b49e166eee7d2b76189e71752746438bad693ec5ce1d352fc160de36c1a5b63aa0ff09063c666572c6f09acd4af8d6eaec138cecc888c02e8c7ecd511181b201468947ed0f5a54d893c680beb7945e3c5053e5137e45737d2263136c6c0e09b2e960e356bc33cc841cc9864237d89b9b6198c53a864a3845a70e1f484f38a243e828386d1256da6b1062fb32637b0f911d04a56d80327cd73eb29ef378d44861d230ebe5625912232f127b8af92622e353a734805f05e2d32ab9a01899723a4ad38f7a683cb734b7cac4af734b07bcd7338d30868c0cc823032a5f74407c19f696be4551c296b981267842f1b1d7a5
            else
              if c < 1 then
                0xe4358ca5240de720e28a73856a5f0e249b30c650093bc74ad68cbbcd5edd17aa8e77500ddfa3593a15c9ad0b72b9b0036481fa832b954493a5f51d216740149201c091949bd667074ee7867b958084286d9774d8625448a6eb2f366a07e8c31d75ace749b44b3c905bb54f721fda320cdcc73955f321289182981b93e9044ae63bd33f0a5267a17b31a67bbf598b0b6573cae5b2ac809d6380954676edb6e0fcde7e039c28245b53ad96a526949b3a78fb95e52302d2c0a28d90d6d9aae9cc1a746477ed6d7e156e3ddaaa67bbb7a6d0aa746858ed9b8cfa101e4def1dad16580ce250e4e4ac285751bdd0a7b4224344968c50b83080e405e724d8f35dd65b6cb4996aab90eccc6
              else
                if c < 2 then
                  0x8c42de53109a9f7183112e32e34d6da5d0718cc159c4f44b6bbd775f690b454870ae32dacf66f7ab2ed504693aea490d094d29a30a94b5f3dc8df54bbb8c8606f4dfcc0ded88652bd1d9d3447b5d49bce70c2255e31a30514e8d251edd537202161603c980a663b358a8ebd2ce1868e493eb43aa53be7ed66dce0cc190694339d1b5a43c494813d073807d59d8a09e2fc9a18c45fced2c7a4f7d74901e3a049e0e57476293b08d0ccad97b36dc84783baef16ab9cb29aef2c6844777fb248eb4400718dc9c95ea1e17cb5d643343cce39b8131ad1432060a8d00dc7051719ab6e08e9c6280900c0a1b91d64d914aab20816da223b55b5fb800652e79c57b4f15b764139988b2e665
                else
                  0xa5c5c5a20e97c31613b8e5b5a2a208206e856d9d6ad5cc506f3b249e014c916dfa35a9c9dbbc5b8b98726996ac775c45e45dcfe145358d59d6e0a4ebd0309a8af21270c6e476b3d349da83c250ec8f0af3e382a6ce4b2c59e509a09285c41872ec32a7627ee119a26a17096e95bd16aa0251dd5bfc3c81b53cf9421e75716d4d1098307026536f5a5dcea7bf02a0596cc96a82202c5d0c6cb454498670e6e8b04e8d30a4c0596689811aae10349e522b2f1a52e7be7b81bd3e08be21fc0b5e27ba3a66710cf65aee80a62e57ba30c38dcb9115ccc0c5815ab3081572205ca646549244f2ee6d95685587df598d064c8e4ddcf28cc80a81213184a51f0023655ea8a3b695da31c76d
          else
            if b < 3 then
              if c < 1 then
                0x13c3bc42b205a0eb371532d998b28c4809a66e66c2a11235804a2b72c494c9da43e9f34cf27eba567d89df498d2900683e15028f73389a0ec1dd50fc8c8706bc849d0b004a1535af00d120ad6b9c8bb798d8d44b6a2af6f33ce2f0a9ed3ded2cc708f554a96cb79e99f3855ca118491715b055d022156dc5e8b9e32c2b1d08ff19bec5d2ecf7efdeb6eea4613205b31032ed9ae4e10c9aa9572263efdb7440a5edf026b5d4d4b154bcea500046d2c2bb1f8199dfe327300a92592b1c2fa0c7353d490a69a9602f0cbba53a529c0196423704797bdd80c671c13c2673c0ddc315f78e2650cea71b18047c7b836faded75db0adfc43dbaee0e1ec28c38971c68936646466dd7d0e843
              else
                0x279bd60ae7278d2389d9adbacb2461a4cea69051ad9030da14d9fa60050baea4352c7dc0269b0cdde42eb1fc54bc4e8ca9b9875af35f68393a942bd89d1af50db2181f18b162a2b88342f17ae6ec683f3603cb1064ec87934e430734e13197e8d65755a9ae4e540b4dcfbabc34827751a9746a9803391ed883ac63b25093545b59a6a481ba6e729a82559ba63b1dec596106bb5302a04fc21e01de47627aded4c23c0f142d341d07bb1c9220371ab00584d96304a28c38bd6e97bcd1a969f36b63ae6c2ee43b3d381da4ec6d673d6bb6a9a916a3463c9cd83bb7b93b26802094c1bac2da6cc22f81de09ec00ae507803541bc626e1f08646c0b547c815f4c19b3049c54189b79422
            else
              0xc3bb160c110e430abbc447332dcef2a09d779fc869653dfb869dad977134ca24f82957f9c1ea0679e73957852617a20422e5db064800b456d530eb46194bae86104d76759b0f8109e94666c8041c5651627796d28fa24b471382b9bad249e02a6037ceed680fcd510fa3275a011ba81da3515c2dc5960126bc95a90296d781ac285237e31900e67fc1273152640ed0cc571ecb0e68a91e5309e9929de9e1ecae4daf65de1fdf57a2dae645612d12c0b1f01e20321a42ad5a39e1b61988e64d316cd8d97dadeb5bb628a4116e529826e9196e5566c4caa8d519b9c3620867452d404d927734aa64189200c680313749ecf151385df1e15b95ec61b94bf08769b83049c9748a92cd22
        else
          if b < 1 then
            if c < 1 then
              0xf102c8e91a801aa96eea7de5403af70742d54ca07814bd729ec4198240cbadfcdc75b3625ed61bb080d80c18f44437fc44c14331e669aee394d655f866b99fdb7d297819cac8d81278374db7244f8f07556cacd2701f10d9e4575a91380cad99668cc80c5968bc86eed993cf78e75560a6dfa4479132b29490b7fbd18c87b2e72a55d3d6775a06a6c2ef6eb6b4a5d0411f4aa156c930a88aadeca58fddec239b608f9db1c608bc773b538543935b1738f0b44227520b402ae3d96fc931f21115ba7aeadae3d3998846dfcd040cda52146de2a0570af385a4a415c06de244aa7cb876b5a84c0a15b6ba4ce996e76501635e51a271b42eadcc0c678032c0ea36539a98622bf47d7545
            else
              if c < 2 then
                0xef23114dae2e8daf0f5305d20ad2878138f2eb73893ad20ea1b3e3850592acbbe677065b933ae64319c53cb1b90eb3533faca2b81570d8fb97ec34dd7a72ac9e333ad5736703a24156b6bbc36b95e12892418e60bacd659f18e7f31a4b5682c975501dc733e321a5d5498638d1602f52060e3694288d6e6d15c6485d568154aa9c657617c4fd019f9c438d5bacd83615506e8f9d2ce3bf231044eab2200768a138f98a70eadae79296aba186bcf3c1d1069c2d1a0a87dfd9e61b78c2e99fc63371edede6c1832543e6ed8bc5b76910d6608a657ec6cc5598a54638cba98daa52d59a803c39c0971ce52a3b6d276159df7226230f7bbb04b34ae1a6592f8b9bc4aa2136d20d23c32a
              else
                0x18d37b8188a0bb6c694906865633a44078a9bda374cf0b35cc99652046b9112f1591e4257281399ac2f737bc236286a2a443741493139a459b0f080d33c5334ecb394fb63c75b51aa461dfa45f08b155de048b7bf061e6251b42bf755503268276ec80241229b719d08ec4b52e6661e0095655d1484a40e6c809ec61a545ef369c9dfe1e11f2e64f6a8c1302b6ab7219a03a0001635edf3a4a3750eebe86ed0c3c5844c3856d835551be4267a1d8761bf61967789353226faf0a40b42d7f28c4b402716042c88af72eb9763a4ac09404160f8ab2bbf146c002bd0fdb066fb8b7514aee7a9ea984c38da265d180e635e41c42c159b183373c2d819862d2829d865906d2cda742b411
          else
            if b < 2 then
              if c < 1 then
                0x724ab951143ac6333731b688c77b1edf39cecf73d66352a204d6a3a2aace17842e8030d2755ccc5f4022912e259f945a1ae2e7122c7bcd7848b14383964a3a21d35caad4dbebced655c8d22a3ba881f3c626b9679813a2566ed2dcc560de719689fc3c74f64aef1da855c08174064e10d892e956d47081ed0182d16cc4127e32dcbb985c69b57012d68804f91c62d68895ee8e6cd75309d28d8d5845033406591558086797ebb09a1a87ce984ca333121b6aeb409b853912a8308926c59cc4989f910ab775a1d4e3cbc0df39dd2c6d1f47e56093338c25a43632fb2797e39d7ce34a527988039db4ac290e5c4149b565ce4f3644fa1b247a0f64a59d0318f4971dbc43c95f56dca8
              else
                0x9273c0cf91101947510d6cf081badb07c0ea814e2d8e4c65a6f73497aed902bb44568e944397e3a9c05e8189dedd8d790127f64f9dcf6b07bb33953475588fc5ed0f56ec3062b2357126c3612e10e8deaa374aaf933a544065965b58d3c0946f44a98f7d31644973c9e15310bef5819a1f1dd799c62df58e26a95b283668f14ba6d3160562840a8d25233904736ed5cdd3a11b3133a9d6a009bcc1720f43025b01736df885d1c6f95e00b189689171f8295563d4c650f597ba2eab02fa7a6a89b0fe528f68d006cbb6503bb12fa599135ab030f1170b84a83d2a2ba10ecd3b7307bc23ca209c98b73389c122683936a5302aab3c82ada93d2e2820c275e1e879a88d017dd80068ae
            else
              0x5e78432b0b7842f2b658db340afe259c96747519915abab49db78bb340ea79a95d1e7be016303caf119a1f2ddf27263cd665cf8dac5d3f27df04d2c2f178401c721cb27d86c1388d4e025d0018c995eba06d6e244143946061ea2557e386879b8c5d23159be7281abc9d7d550dcede8d6832451d4088f4926f96eae8cbf9047c8f0b646fc6005da9483094b52ab73391c481e977cd085686f9a59dae0e33d38e9a02bac3901fb5fc285e566a520baa3a6898e391b8cd8b209b68ca4c00235d4f4a8a9be5406d1a5b1b5798cea307c4269e37754da054b3e9b5f08324050340871cdd4023cecc1c0f7c31e3ada2b57e78b9671968cee1e95a8c3716a1ca95e397620e3d89a9147616
      else
        if a < 24 then
          if b < 1 then
            if c < 1 then
              0x6ece2a7f36293f91d024b44074b5e135484060a019689ce32702561ba9b643a13b2ca92cb9deb4d0b7c12a67f6aa0d63725220b00be79dbbd386974e0e305f3720d9e40b56385d12b4b2abe561d9c71ceacaf3acd4a01acc815be90a74825dea39e05ea872cfd2441f79c6c382a2a7e98a9eae9e2a3383a95c207ce718b5371b685938f334e0bbac68875e2c031d5ef28016b88802b5796e82f00c9be926db3e75872b4b40c6620748406cb3a7ddc2b67199d974911b68c46aae6a37873c1d35491201314e2b8f2639721e0d271efc3c21b50b93c128dddb40bbb84fcb048b5e9fe597320a286828ecaec1ecdd2da3d5cbb568b5e8b822e634b34c116d82e4148c6d032c76167a65
            else
              0x45ae1be7ab3bef22ad7d88fcf1bd73b8113110612a687bde78b5c7470dc30205c24ed62e205a02f1d356d2eb53701101682737c68e08a114016e2d639e9cd8e64a4eb76f0b49d5487437d736c8c06ce68fa687dc35cb655828601c60839364c399a8995c856672f329be5caaf2c969c6513839c3c268157b14175a2541d6de7d5a664d27335c4069ec69c21f2edb4453c84157b55807e94ed8a14a889a46db239c840357d65ea481e28436823c7092dd4ce8264f6cf09779bdee3cde4507625fba1328893edb757a09d63d5be6bb9545f47226c70d57b0a7f17b2fb07100e00b195aeb2eb5eb65d8188d81ee6ab6856d6b3a567c682bb537dd82fb4fbd97b32b10cce7af1ec9a422
          else
            0x8b88035351c7400e3c5e1e3229b437d14aa90587e58dbdb2f39ba02a86608d6beaa90dad122d052f3a5c853154ab1b5101ec9d61938e7c961005a969a8a2ef6699d5c3b006839e935e4ed3179a3ae7a1d998b5cdab42df63a303e652bc7a0b5377349f233c8b9c1859c3a9ac0f5b4eac905c54ee341c40d0b44021efb21c33776ca79c4416131c0b54e8c2dd2a4b8a8ed6752a51ab20538918dd5b687a504f259e9e536c9090b500d58a072d935287820482808ab5888f5e582eb5c88798e988cd6c827acdcd79820b431c280c8c7b16d1e8d833547f6a200aa9ab154db5cfa146ba0bb18a74e8a12da1d0c636c218fbdad398d5ed408669e9416bd915ff3b588047372bea21e0e7
        else
          0x3a74422208af0a23ab0a5e2e591944982dd5c07356472617ad78736f5a1cdc5b6d0f1c9ae8bd00cc124e85b99610b32133239d039d6438f52a02f157210959a5f7dd1f58c2320911896db4271684d04a5b53636b59f95b03740fc0bb23368b227886c3d4fd527782c4c52dee14358433998d6793d12aabd28749e89dd19dc307dfe8dbb9369ccb285494330ddcb90543df4d08918ccc3566a00629a4cd9ccc782bcc58edc44050f11c05368524e03e04f9b5ad107dfb0e640cf9833c55307840edebf7021dc116ba5506fbd2c629747a235a2d9353bd272d6d746cbb86dc9dcbb52e6ec9d8365772876e00dbe18f4423bcacd452e8f98c44da890940e8dbe5b228f07377accc5899

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 11008)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 5504)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2752)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1376)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 688)) &&& 0xffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 344)) &&& 0xffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 172)) &&& 0xffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 86)) &&& 0x3ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff
  let x := (x ||| (x <<< 43)) &&& 0x1f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 61 49 63 8796093022207 352 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 60 :=
  certifiedLie 61 49 63 8796093022207 352 pick data valid

#print axioms TasakaFour.Packed.N060.iso
end TasakaFour.Packed.N060
