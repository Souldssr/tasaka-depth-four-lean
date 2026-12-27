import FourLieCertificate

/-! Kernel-checked witness for weight 56. -/
namespace TasakaFour.Packed.N056
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 22 :=
  if i < 140 then
    if i < 70 then
      if i < 35 then
        if i < 17 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  ⟨0,1,0,21,rfl⟩
                else
                  ⟨0,1,1,20,rfl⟩
              else
                if i < 3 then
                  ⟨0,1,2,19,rfl⟩
                else
                  ⟨0,1,3,18,rfl⟩
            else
              if i < 6 then
                if i < 5 then
                  ⟨0,1,4,17,rfl⟩
                else
                  ⟨0,1,5,16,rfl⟩
              else
                if i < 7 then
                  ⟨0,1,6,15,rfl⟩
                else
                  ⟨0,1,7,14,rfl⟩
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  ⟨0,1,8,13,rfl⟩
                else
                  ⟨0,1,9,12,rfl⟩
              else
                if i < 11 then
                  ⟨0,1,10,11,rfl⟩
                else
                  ⟨0,1,11,10,rfl⟩
            else
              if i < 14 then
                if i < 13 then
                  ⟨0,1,12,9,rfl⟩
                else
                  ⟨0,1,13,8,rfl⟩
              else
                if i < 15 then
                  ⟨0,1,14,7,rfl⟩
                else
                  if i < 16 then
                    ⟨0,1,15,6,rfl⟩
                  else
                    ⟨0,1,16,5,rfl⟩
        else
          if i < 26 then
            if i < 21 then
              if i < 19 then
                if i < 18 then
                  ⟨0,1,17,4,rfl⟩
                else
                  ⟨0,2,0,20,rfl⟩
              else
                if i < 20 then
                  ⟨0,2,1,19,rfl⟩
                else
                  ⟨0,2,2,18,rfl⟩
            else
              if i < 23 then
                if i < 22 then
                  ⟨0,2,3,17,rfl⟩
                else
                  ⟨0,2,4,16,rfl⟩
              else
                if i < 24 then
                  ⟨0,2,5,15,rfl⟩
                else
                  if i < 25 then
                    ⟨0,2,6,14,rfl⟩
                  else
                    ⟨0,2,7,13,rfl⟩
          else
            if i < 30 then
              if i < 28 then
                if i < 27 then
                  ⟨0,2,8,12,rfl⟩
                else
                  ⟨0,2,9,11,rfl⟩
              else
                if i < 29 then
                  ⟨0,2,10,10,rfl⟩
                else
                  ⟨0,2,11,9,rfl⟩
            else
              if i < 32 then
                if i < 31 then
                  ⟨0,2,12,8,rfl⟩
                else
                  ⟨0,2,13,7,rfl⟩
              else
                if i < 33 then
                  ⟨0,2,14,6,rfl⟩
                else
                  if i < 34 then
                    ⟨0,2,15,5,rfl⟩
                  else
                    ⟨0,2,16,4,rfl⟩
      else
        if i < 52 then
          if i < 43 then
            if i < 39 then
              if i < 37 then
                if i < 36 then
                  ⟨0,2,17,3,rfl⟩
                else
                  ⟨0,3,1,18,rfl⟩
              else
                if i < 38 then
                  ⟨0,3,2,17,rfl⟩
                else
                  ⟨0,3,3,16,rfl⟩
            else
              if i < 41 then
                if i < 40 then
                  ⟨0,3,4,15,rfl⟩
                else
                  ⟨0,3,5,14,rfl⟩
              else
                if i < 42 then
                  ⟨0,3,6,13,rfl⟩
                else
                  ⟨0,3,7,12,rfl⟩
          else
            if i < 47 then
              if i < 45 then
                if i < 44 then
                  ⟨0,3,8,11,rfl⟩
                else
                  ⟨0,3,9,10,rfl⟩
              else
                if i < 46 then
                  ⟨0,3,10,9,rfl⟩
                else
                  ⟨0,3,11,8,rfl⟩
            else
              if i < 49 then
                if i < 48 then
                  ⟨0,3,12,7,rfl⟩
                else
                  ⟨0,3,13,6,rfl⟩
              else
                if i < 50 then
                  ⟨0,3,14,5,rfl⟩
                else
                  if i < 51 then
                    ⟨0,3,15,4,rfl⟩
                  else
                    ⟨0,3,16,3,rfl⟩
        else
          if i < 61 then
            if i < 56 then
              if i < 54 then
                if i < 53 then
                  ⟨0,4,0,18,rfl⟩
                else
                  ⟨0,4,1,17,rfl⟩
              else
                if i < 55 then
                  ⟨0,4,2,16,rfl⟩
                else
                  ⟨0,4,3,15,rfl⟩
            else
              if i < 58 then
                if i < 57 then
                  ⟨0,4,4,14,rfl⟩
                else
                  ⟨0,4,5,13,rfl⟩
              else
                if i < 59 then
                  ⟨0,4,6,12,rfl⟩
                else
                  if i < 60 then
                    ⟨0,4,7,11,rfl⟩
                  else
                    ⟨0,4,8,10,rfl⟩
          else
            if i < 65 then
              if i < 63 then
                if i < 62 then
                  ⟨0,4,9,9,rfl⟩
                else
                  ⟨0,4,10,8,rfl⟩
              else
                if i < 64 then
                  ⟨0,4,11,7,rfl⟩
                else
                  ⟨0,4,12,6,rfl⟩
            else
              if i < 67 then
                if i < 66 then
                  ⟨0,4,13,5,rfl⟩
                else
                  ⟨0,4,14,4,rfl⟩
              else
                if i < 68 then
                  ⟨0,4,15,3,rfl⟩
                else
                  if i < 69 then
                    ⟨0,5,1,16,rfl⟩
                  else
                    ⟨0,5,2,15,rfl⟩
    else
      if i < 105 then
        if i < 87 then
          if i < 78 then
            if i < 74 then
              if i < 72 then
                if i < 71 then
                  ⟨0,5,3,14,rfl⟩
                else
                  ⟨0,5,4,13,rfl⟩
              else
                if i < 73 then
                  ⟨0,5,5,12,rfl⟩
                else
                  ⟨0,5,6,11,rfl⟩
            else
              if i < 76 then
                if i < 75 then
                  ⟨0,5,7,10,rfl⟩
                else
                  ⟨0,5,8,9,rfl⟩
              else
                if i < 77 then
                  ⟨0,5,9,8,rfl⟩
                else
                  ⟨0,5,10,7,rfl⟩
          else
            if i < 82 then
              if i < 80 then
                if i < 79 then
                  ⟨0,5,11,6,rfl⟩
                else
                  ⟨0,5,12,5,rfl⟩
              else
                if i < 81 then
                  ⟨0,5,13,4,rfl⟩
                else
                  ⟨0,5,14,3,rfl⟩
            else
              if i < 84 then
                if i < 83 then
                  ⟨0,6,1,15,rfl⟩
                else
                  ⟨0,6,2,14,rfl⟩
              else
                if i < 85 then
                  ⟨0,6,3,13,rfl⟩
                else
                  if i < 86 then
                    ⟨0,6,4,12,rfl⟩
                  else
                    ⟨0,6,5,11,rfl⟩
        else
          if i < 96 then
            if i < 91 then
              if i < 89 then
                if i < 88 then
                  ⟨0,6,6,10,rfl⟩
                else
                  ⟨0,6,7,9,rfl⟩
              else
                if i < 90 then
                  ⟨0,6,8,8,rfl⟩
                else
                  ⟨0,6,9,7,rfl⟩
            else
              if i < 93 then
                if i < 92 then
                  ⟨0,6,10,6,rfl⟩
                else
                  ⟨0,6,11,5,rfl⟩
              else
                if i < 94 then
                  ⟨0,6,12,4,rfl⟩
                else
                  if i < 95 then
                    ⟨0,6,13,3,rfl⟩
                  else
                    ⟨0,6,14,2,rfl⟩
          else
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  ⟨0,7,1,14,rfl⟩
                else
                  ⟨0,7,2,13,rfl⟩
              else
                if i < 99 then
                  ⟨0,7,3,12,rfl⟩
                else
                  ⟨0,7,4,11,rfl⟩
            else
              if i < 102 then
                if i < 101 then
                  ⟨0,7,5,10,rfl⟩
                else
                  ⟨0,7,6,9,rfl⟩
              else
                if i < 103 then
                  ⟨0,7,7,8,rfl⟩
                else
                  if i < 104 then
                    ⟨0,7,8,7,rfl⟩
                  else
                    ⟨0,7,9,6,rfl⟩
      else
        if i < 122 then
          if i < 113 then
            if i < 109 then
              if i < 107 then
                if i < 106 then
                  ⟨0,7,10,5,rfl⟩
                else
                  ⟨0,7,11,4,rfl⟩
              else
                if i < 108 then
                  ⟨0,7,12,3,rfl⟩
                else
                  ⟨0,8,2,12,rfl⟩
            else
              if i < 111 then
                if i < 110 then
                  ⟨0,8,3,11,rfl⟩
                else
                  ⟨0,8,4,10,rfl⟩
              else
                if i < 112 then
                  ⟨0,8,5,9,rfl⟩
                else
                  ⟨0,8,6,8,rfl⟩
          else
            if i < 117 then
              if i < 115 then
                if i < 114 then
                  ⟨0,8,7,7,rfl⟩
                else
                  ⟨0,8,8,6,rfl⟩
              else
                if i < 116 then
                  ⟨0,8,9,5,rfl⟩
                else
                  ⟨0,8,10,4,rfl⟩
            else
              if i < 119 then
                if i < 118 then
                  ⟨0,8,11,3,rfl⟩
                else
                  ⟨0,8,12,2,rfl⟩
              else
                if i < 120 then
                  ⟨0,9,1,12,rfl⟩
                else
                  if i < 121 then
                    ⟨0,9,2,11,rfl⟩
                  else
                    ⟨0,9,3,10,rfl⟩
        else
          if i < 131 then
            if i < 126 then
              if i < 124 then
                if i < 123 then
                  ⟨0,9,4,9,rfl⟩
                else
                  ⟨0,9,5,8,rfl⟩
              else
                if i < 125 then
                  ⟨0,9,6,7,rfl⟩
                else
                  ⟨0,9,7,6,rfl⟩
            else
              if i < 128 then
                if i < 127 then
                  ⟨0,9,8,5,rfl⟩
                else
                  ⟨0,9,9,4,rfl⟩
              else
                if i < 129 then
                  ⟨0,9,10,3,rfl⟩
                else
                  if i < 130 then
                    ⟨0,9,11,2,rfl⟩
                  else
                    ⟨0,10,2,10,rfl⟩
          else
            if i < 135 then
              if i < 133 then
                if i < 132 then
                  ⟨0,10,3,9,rfl⟩
                else
                  ⟨0,10,4,8,rfl⟩
              else
                if i < 134 then
                  ⟨0,10,5,7,rfl⟩
                else
                  ⟨0,10,6,6,rfl⟩
            else
              if i < 137 then
                if i < 136 then
                  ⟨0,10,7,5,rfl⟩
                else
                  ⟨0,10,8,4,rfl⟩
              else
                if i < 138 then
                  ⟨0,10,9,3,rfl⟩
                else
                  if i < 139 then
                    ⟨0,10,10,2,rfl⟩
                  else
                    ⟨0,11,2,9,rfl⟩
  else
    if i < 210 then
      if i < 175 then
        if i < 157 then
          if i < 148 then
            if i < 144 then
              if i < 142 then
                if i < 141 then
                  ⟨0,11,3,8,rfl⟩
                else
                  ⟨0,11,4,7,rfl⟩
              else
                if i < 143 then
                  ⟨0,11,5,6,rfl⟩
                else
                  ⟨0,11,6,5,rfl⟩
            else
              if i < 146 then
                if i < 145 then
                  ⟨0,11,7,4,rfl⟩
                else
                  ⟨0,11,8,3,rfl⟩
              else
                if i < 147 then
                  ⟨0,12,2,8,rfl⟩
                else
                  ⟨0,12,3,7,rfl⟩
          else
            if i < 152 then
              if i < 150 then
                if i < 149 then
                  ⟨0,12,4,6,rfl⟩
                else
                  ⟨0,12,5,5,rfl⟩
              else
                if i < 151 then
                  ⟨0,12,6,4,rfl⟩
                else
                  ⟨0,12,7,3,rfl⟩
            else
              if i < 154 then
                if i < 153 then
                  ⟨0,12,8,2,rfl⟩
                else
                  ⟨0,13,3,6,rfl⟩
              else
                if i < 155 then
                  ⟨0,13,4,5,rfl⟩
                else
                  if i < 156 then
                    ⟨0,13,5,4,rfl⟩
                  else
                    ⟨0,13,6,3,rfl⟩
        else
          if i < 166 then
            if i < 161 then
              if i < 159 then
                if i < 158 then
                  ⟨0,14,2,6,rfl⟩
                else
                  ⟨0,14,3,5,rfl⟩
              else
                if i < 160 then
                  ⟨0,14,4,4,rfl⟩
                else
                  ⟨0,14,5,3,rfl⟩
            else
              if i < 163 then
                if i < 162 then
                  ⟨0,14,6,2,rfl⟩
                else
                  ⟨0,15,3,4,rfl⟩
              else
                if i < 164 then
                  ⟨0,15,4,3,rfl⟩
                else
                  if i < 165 then
                    ⟨0,15,5,2,rfl⟩
                  else
                    ⟨1,3,1,17,rfl⟩
          else
            if i < 170 then
              if i < 168 then
                if i < 167 then
                  ⟨1,3,2,16,rfl⟩
                else
                  ⟨1,3,3,15,rfl⟩
              else
                if i < 169 then
                  ⟨1,3,4,14,rfl⟩
                else
                  ⟨1,3,5,13,rfl⟩
            else
              if i < 172 then
                if i < 171 then
                  ⟨1,3,6,12,rfl⟩
                else
                  ⟨1,3,7,11,rfl⟩
              else
                if i < 173 then
                  ⟨1,3,8,10,rfl⟩
                else
                  if i < 174 then
                    ⟨1,3,9,9,rfl⟩
                  else
                    ⟨1,3,10,8,rfl⟩
      else
        if i < 192 then
          if i < 183 then
            if i < 179 then
              if i < 177 then
                if i < 176 then
                  ⟨1,3,11,7,rfl⟩
                else
                  ⟨1,3,12,6,rfl⟩
              else
                if i < 178 then
                  ⟨1,3,13,5,rfl⟩
                else
                  ⟨1,3,14,4,rfl⟩
            else
              if i < 181 then
                if i < 180 then
                  ⟨1,4,2,15,rfl⟩
                else
                  ⟨1,4,3,14,rfl⟩
              else
                if i < 182 then
                  ⟨1,4,4,13,rfl⟩
                else
                  ⟨1,4,5,12,rfl⟩
          else
            if i < 187 then
              if i < 185 then
                if i < 184 then
                  ⟨1,4,6,11,rfl⟩
                else
                  ⟨1,4,7,10,rfl⟩
              else
                if i < 186 then
                  ⟨1,4,8,9,rfl⟩
                else
                  ⟨1,4,9,8,rfl⟩
            else
              if i < 189 then
                if i < 188 then
                  ⟨1,4,10,7,rfl⟩
                else
                  ⟨1,4,11,6,rfl⟩
              else
                if i < 190 then
                  ⟨1,4,12,5,rfl⟩
                else
                  if i < 191 then
                    ⟨1,4,13,4,rfl⟩
                  else
                    ⟨1,5,2,14,rfl⟩
        else
          if i < 201 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  ⟨1,5,3,13,rfl⟩
                else
                  ⟨1,5,4,12,rfl⟩
              else
                if i < 195 then
                  ⟨1,5,5,11,rfl⟩
                else
                  ⟨1,5,6,10,rfl⟩
            else
              if i < 198 then
                if i < 197 then
                  ⟨1,5,7,9,rfl⟩
                else
                  ⟨1,5,8,8,rfl⟩
              else
                if i < 199 then
                  ⟨1,5,9,7,rfl⟩
                else
                  if i < 200 then
                    ⟨1,5,10,6,rfl⟩
                  else
                    ⟨1,5,11,5,rfl⟩
          else
            if i < 205 then
              if i < 203 then
                if i < 202 then
                  ⟨1,5,12,4,rfl⟩
                else
                  ⟨1,5,13,3,rfl⟩
              else
                if i < 204 then
                  ⟨1,6,2,13,rfl⟩
                else
                  ⟨1,6,3,12,rfl⟩
            else
              if i < 207 then
                if i < 206 then
                  ⟨1,6,4,11,rfl⟩
                else
                  ⟨1,6,5,10,rfl⟩
              else
                if i < 208 then
                  ⟨1,6,6,9,rfl⟩
                else
                  if i < 209 then
                    ⟨1,6,7,8,rfl⟩
                  else
                    ⟨1,6,8,7,rfl⟩
    else
      if i < 245 then
        if i < 227 then
          if i < 218 then
            if i < 214 then
              if i < 212 then
                if i < 211 then
                  ⟨1,6,9,6,rfl⟩
                else
                  ⟨1,6,10,5,rfl⟩
              else
                if i < 213 then
                  ⟨1,6,11,4,rfl⟩
                else
                  ⟨1,7,3,11,rfl⟩
            else
              if i < 216 then
                if i < 215 then
                  ⟨1,7,4,10,rfl⟩
                else
                  ⟨1,7,5,9,rfl⟩
              else
                if i < 217 then
                  ⟨1,7,6,8,rfl⟩
                else
                  ⟨1,7,7,7,rfl⟩
          else
            if i < 222 then
              if i < 220 then
                if i < 219 then
                  ⟨1,7,8,6,rfl⟩
                else
                  ⟨1,7,9,5,rfl⟩
              else
                if i < 221 then
                  ⟨1,7,10,4,rfl⟩
                else
                  ⟨1,7,11,3,rfl⟩
            else
              if i < 224 then
                if i < 223 then
                  ⟨1,8,2,11,rfl⟩
                else
                  ⟨1,8,3,10,rfl⟩
              else
                if i < 225 then
                  ⟨1,8,4,9,rfl⟩
                else
                  if i < 226 then
                    ⟨1,8,5,8,rfl⟩
                  else
                    ⟨1,8,6,7,rfl⟩
        else
          if i < 236 then
            if i < 231 then
              if i < 229 then
                if i < 228 then
                  ⟨1,8,7,6,rfl⟩
                else
                  ⟨1,8,8,5,rfl⟩
              else
                if i < 230 then
                  ⟨1,8,9,4,rfl⟩
                else
                  ⟨1,8,10,3,rfl⟩
            else
              if i < 233 then
                if i < 232 then
                  ⟨1,9,3,9,rfl⟩
                else
                  ⟨1,9,4,8,rfl⟩
              else
                if i < 234 then
                  ⟨1,9,5,7,rfl⟩
                else
                  if i < 235 then
                    ⟨1,9,6,6,rfl⟩
                  else
                    ⟨1,9,7,5,rfl⟩
          else
            if i < 240 then
              if i < 238 then
                if i < 237 then
                  ⟨1,9,8,4,rfl⟩
                else
                  ⟨1,9,9,3,rfl⟩
              else
                if i < 239 then
                  ⟨1,10,3,8,rfl⟩
                else
                  ⟨1,10,4,7,rfl⟩
            else
              if i < 242 then
                if i < 241 then
                  ⟨1,10,5,6,rfl⟩
                else
                  ⟨1,10,6,5,rfl⟩
              else
                if i < 243 then
                  ⟨1,10,7,4,rfl⟩
                else
                  if i < 244 then
                    ⟨1,11,3,7,rfl⟩
                  else
                    ⟨1,11,4,6,rfl⟩
      else
        if i < 262 then
          if i < 253 then
            if i < 249 then
              if i < 247 then
                if i < 246 then
                  ⟨1,11,5,5,rfl⟩
                else
                  ⟨1,11,6,4,rfl⟩
              else
                if i < 248 then
                  ⟨1,11,7,3,rfl⟩
                else
                  ⟨1,12,4,5,rfl⟩
            else
              if i < 251 then
                if i < 250 then
                  ⟨1,12,5,4,rfl⟩
                else
                  ⟨1,13,3,5,rfl⟩
              else
                if i < 252 then
                  ⟨2,5,3,12,rfl⟩
                else
                  ⟨2,5,4,11,rfl⟩
          else
            if i < 257 then
              if i < 255 then
                if i < 254 then
                  ⟨2,5,5,10,rfl⟩
                else
                  ⟨2,5,6,9,rfl⟩
              else
                if i < 256 then
                  ⟨2,5,7,8,rfl⟩
                else
                  ⟨2,5,8,7,rfl⟩
            else
              if i < 259 then
                if i < 258 then
                  ⟨2,5,9,6,rfl⟩
                else
                  ⟨2,5,10,5,rfl⟩
              else
                if i < 260 then
                  ⟨2,6,4,10,rfl⟩
                else
                  if i < 261 then
                    ⟨2,6,5,9,rfl⟩
                  else
                    ⟨2,6,6,8,rfl⟩
        else
          if i < 271 then
            if i < 266 then
              if i < 264 then
                if i < 263 then
                  ⟨2,6,7,7,rfl⟩
                else
                  ⟨2,6,8,6,rfl⟩
              else
                if i < 265 then
                  ⟨2,6,9,5,rfl⟩
                else
                  ⟨2,6,10,4,rfl⟩
            else
              if i < 268 then
                if i < 267 then
                  ⟨2,7,4,9,rfl⟩
                else
                  ⟨2,7,5,8,rfl⟩
              else
                if i < 269 then
                  ⟨2,7,6,7,rfl⟩
                else
                  if i < 270 then
                    ⟨2,7,7,6,rfl⟩
                  else
                    ⟨2,7,8,5,rfl⟩
          else
            if i < 275 then
              if i < 273 then
                if i < 272 then
                  ⟨2,7,9,4,rfl⟩
                else
                  ⟨2,8,4,8,rfl⟩
              else
                if i < 274 then
                  ⟨2,8,5,7,rfl⟩
                else
                  ⟨2,8,6,6,rfl⟩
            else
              if i < 277 then
                if i < 276 then
                  ⟨2,8,7,5,rfl⟩
                else
                  ⟨2,8,8,4,rfl⟩
              else
                if i < 278 then
                  ⟨2,9,4,7,rfl⟩
                else
                  if i < 279 then
                    ⟨2,9,5,6,rfl⟩
                  else
                    ⟨2,9,6,5,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 17 then
    if a < 14 then
      if a < 12 then
        0x0
      else
        if a < 13 then
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 8 then
                  if c < 6 then
                    0x0
                  else
                    if c < 7 then
                      0x6cfe6a4b0aa17af7715da407cc61913e7d5add88475aa8c72f889f0dc702141990afad3b404f3200375c4d08e83470bba6740af2dac74c030bebc529e45913f33e59b353a8476b7530eef235ab4789e3f3e94c91118be23c111762a67ac1f589c57b794f7090af88ab598ba563c039609ad46ec63c44451ab554ecaf2b55a40015b9a268b858a7302e8d83b77069dc88ed429cecc2ad1716532c629d09e7d3214db0753786dadbe80d4e8770db7b1ee7f3b1a971a9b0d27ce670356afb86ad8ac6d0cbe71113eb98edf0a6403b6ad5176ad5
                    else
                      0x6666290dcba7969af64c95db3f7bf58f6d95bc4eec170e9971a86d764a2f8aae1dec99c1a39c0a900b641f54a75ea24b02ca565a9cc6a5583609ce45d00e2e3009394a204fa401582f31c10d767ce47bec01442cd041174511f036879cac676da4a5c35b8af7acf1abf31234893bacc1f3c40957b55350e30d72b5aeb09476f1fbce6872e0a2ac067359b1d1dbb0d6ee31e2277415c95995cb32b45a759452ea717b4a3a9cc28c8a8a648b824081dd86810704d3cac21b22040f6d7c09ecc80c9e59ebca7a1f2961a95e29f36b346ebf655d
                else
                  if c < 9 then
                    0xac52185271ccef7c6f5d9201c012e5cdad6393cb024544970f1a4e2654e9cdaf2281482aaabc3cd6d58c5dd7f5d8064a219f1572389490cec63b7acc0171cff21d3b7ba55b0f33d88f9cee067718473e09087e9db6203106f19a9909f2e804932f8c76204a6b8a9c4a16adcad36862b70bca40042a416387cf861686c0cf82d703949726d0b49cefac8a8806a92b581e651ded16734d09a48d8e4ad5bf269a01c7cd636d1e7ddad999ba191c4d152c1a344c5039ab3eb9426b4c13861dc9292e13a3ef644a4e1b4bad5d454fc6f6a0696bf9
                  else
                    if c < 10 then
                      0xb8d64f89ad4aae7261de89c49c72b16e3135820729517474254c949d83302337f4bb6a33a22e1d4c64994920d25d7bd9b416f896cbda0c2cb0d74c355a2f3922484e844582aa03e8a26e03a752d9d2e0f23e2c7ad5d010b1323ca9210f5d14a626de394b283842eeb7e51c3320c6e3950ac8d39303735e58cef55aa7c3202af0f2da60586d74af76b7149398e7cae213e8b8a3cf59c6b42c271d3142bccd724b700432e2c177269228b184e5fbba57b36462a6dae3a2a2ab7329462971b30b4186db0b05cb32c82e010680327ecae05c7094
                    else
                      0x1e368394db7bde17aa84a2b16ec3865d8889f3c7ef80bbb0e33651c581b952d75b30805905d9c68264e5de6063a80912a52130d89aa564b9780a20970c1a25bc73d62c366d9462c6696a55dcdee1ea36ac50de9e88d16189fbf0185cf2f20eef2504353da7f9218a963daa4aa87a0eb1c94861bc93edf5c4d64d65adc5faf0358fd45efc158a9132b41385754ef33a207ec9d598dbe6bd3eef35046ac19b1b3d7b039c0eed969deca4ad5051abe5c380316d36ad6cba229410d97286b00e5817b8d58f1518d520891ea570a134a92a35b13c
              else
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0x269879bf1333e810187efe27723f3727a7611134f61b89273cca6c0db4745718ace716ceb79f1b6927607b67edaef0832de446daab85681222b98253ef1894bd84e2a4006d159c056b84870af9ec0b039520f17a2b4c8365cde357968a754d2b36f3dbe0bbbb6790c21825b1b8694721e0c1d83eac8c84c5366aa40582f25b85bb96008935ed97d39821a75a32683eac0342e0d9a5e8d26f24b31831bd51f6732c273005d842820b8464d4a404e3079b45e75533818e79b558154e245fb3b2af7606545c78ad4e9cc93b379dd3a5db79fbad
                    else
                      0x693c97804382c262544c19a3cd5e7667724c5f0f1946d05d379d3ab2f51a6e41540b915e9f219755d94bba0cb434649ce4b8e550b1815f13539207a29e30f1bf257a3212b784aa20e77d1ee9045a522a616c7374f333c60db95fed94c6e0f8071dd6b1a868a21c21d1df9b0c78a172a9e651c9c7270aa55642f1c1aedd0755dd19050108688b17e065a358cb4c992a4be88dd290a01f9926971cb790e80572eb767b1dd4839681022b278b3aae4c0044eee4d0290ac2c048f8ef164d10855f1baccf0b641221cead587ccccbb4f09fa470b2
                  else
                    if c < 3 then
                      0x9374c74000857d031516a879d00a5b0a848136d92f3cbd2b63233c0a5e173d07e481050b477a072ad1ec8dbc8adaa141eb1bf0b63a2a004ecf46b69a02f569bf9a899a79f35043981144d9dc34229cf8751305840cce426e1ca299f42057c9823f484caed22aece52ae619f77306a09db72741dc2f197df310a46b19c18fb79c75a77ad3dac6978609eda1fe102f3711889d798f6cc7d3505529ce6f7304bc02a695b31974427a599a4f2be7281e3976f6b7b9253ab8624e40b3172b842d707b05ccdb0f2a5b8d18a1696d9363ad03ea6431
                    else
                      if c < 4 then
                        0x28b9b18958b95411cc34b6513925139f811b398d97a1748b4cf8a42539418ad318581f01a866f42f836113080ad705d5004816a258c2095a02df2de00981b105873425b6dfcced635e0e6923393826fae1b233add70382a8b552d1c7c5f19601790421b745121b9a02b61a6b629561c0f59d630302c8cec6e0d3315433c35fc90c0c82fc447ec6cded1e9217c672a8e618f1aa0d58737aa7f742885aeadc93bad31fbce3174c7e44aa919c5a16312b7d4cb77d40333d41e91c808417e59b249d68d6cc8387da0a47e92ef1b50d714b598374
                      else
                        0x74f80933980f233907c9be336ca5ecdcc523b26741c3cbe80af45b8f9cf3972488215005c9f7e57a32c858d24bd8c753dce1d9bb40024c6cdc25d021024829303c9d42496fc706347a99582addb91ccb28bdae72eaa758b70308bba6675b8cf689b3574ec6232622b9809547b365e2a2666b460a2aa4675b7e1447cda63b7ec695b1671b59aa8ff23cacab087180def559959c46df24b81e30eee48b50422097101faae6c81f10d2dce4ae12dac1e36ce320a6f1bd4aea2d48230508d738c620ed5c1a282b2ca3abc69ae915c5776f3a520e
                else
                  if c < 7 then
                    if c < 6 then
                      0xb19494d837a478c04fbe3a8a59fc77bd7d6e5e89882527b522914a0df19ee0965c5c10362d681430f7566d440b06994a935e84345d8c8ec94762f283ea9620301291be50afbd1bf1c1d04c303ce22735b542a08f820a6c1a513981020118796f6c11835dfd3ce1af338e281fbe2a9d3e078a9c48d7207351c0cb9b4cd36844f315d27d694d2b4fea34a18a499bcefc4331ca1a205ecbbebe67ac7296a701390813f5c8d7c2bc878134358328639ea2176a591b02a742c0cac76e318eb2e19178a12710577c8f8482237ea0a7064a3a2abc3c
                    else
                      0xdac0d20c5dd893964c39258b22377af1b5105ec9a56803121da78a239cf4ae6256e756664313b261643492eae79d58f99209f51606ad474927034ecc9ba2abec91aaf3123816bcb2547ab3b75658c967e2245a9ecaeb288a0872db09d08f1e999541f12cc6b3211f32bc3b6fdc0742700f0349cb4f5f5b3c84613b6985749fc9f536a00770cb71d9b51472956a81491ed58773dcd792e9d9f698251535982fcac69f70fa585b308f3e48a21c0d46cf552f1e54672137e2da064a4796715b1412cbcee63c15dadf5197a1da52368be9a46a63
                  else
                    if c < 8 then
                      0xef2c523c21c2320eddf288e6cefa9f8a39ca7b49e380cb00de7ecbc022f4017a7b95a63ba2f25d9ea50fdc627bead9b2c59ed88ef52fc5391dbef212bb5b4b12b166968a2f7856f2b6c4a010626e8f94e7b1077ba2f3a7f0bdc2e9195f1aed2e9f82d4a825ce42b403514bb22f924d7ca436e60a1974ccef566bf46237afb654804d3d09e24c3221f54e637bdaca9bcd2a3a0987ce0b9a18caaaf3313808966c9278143c34788d5c5557a37402d951f9a527ca272a41513b7f23b2c2b2c583bbd646ea2433f8a85c9e99904cd2dd6f423379
                    else
                      if c < 9 then
                        0x5d8c27b6a6333806e4b1b1d40fa959aa68265654c7738972a3cbd8a1c64d80770d95a0a1270d84f0829f018678e9c31847aad0c5977a1e5d120665a2b02768cf2ce19c9cbb25bb767c7753ae9a8b12685b2c7749ed66d10734e060f29e5ade2eab056f1a7e435bb5b4245d1dd2ce0d84b51eb4e5f140fb9ba18d5b53714288a576bc4068004227ca4909e665870baeb5cc8a94a270b630344def0e2e5b90a6aed7f0aadbde100b04bc94ee110750d337a90b455ee24a8dbd200dc9d3f810f69c8f0d476c82e74cf0cac5bdb265f3aa4fbca3
                      else
                        0xd63d66771bee4416b097788fd764157db1f4e417d25d1d587404d08f83422c7e56b9dec24f4c375aef1c725ede11a00b98b14a6776988295672c01e33c2b272d6e81765ba2859b418dd3a468a273f0d57bc21d66512250477b47b81b208ea8677010c8222b9a642aab7e3ae989213528f1f41af873c6879f8a22609f1b631508856830fb81dbecb8376a09c58044ad15755a4d2ed7c690d26e2c160b960a09d73157211161e8a7110110815359ea5cba19f1eb44b1f0d0da0652392dab2dc26718ad7bb35f057aad72a3960e06c8c6b24852
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x7e14f144ae9dad33467359231b1138697d6c3a78df45938d0e0da7ea30eeb38b57a5fdaed623a2bf2a1d515ac4a16e8da4b66269458c4524c7ececaf01f92759ba1696e27333c0b3dab167293428af07c3c73dc51765b342716c83ad049d0baa6731de1608a9d4b38495c009b0394f602ecde19aab67a07c33cf0d406975dcaaa2db83df16ea47e31dbb60825aa319101d761b7bae6ab1ac338ae53aa8a54cab772f894bc67a3baf1fb4dd90ed598f6b325ab270a9c40ee9186c82a27a6bc18f05e0c03cb48024ec012297eae00b3b587e03
                    else
                      0x85b1e121fbde9c3ca71345cddf47b0270ec530cf277549498f69b92a4e068800b25f77267f3628549edfa13a80f30c247c026f8c6b49156542474d59326c24609b93b49f3c7db39e7fc362d0070acf8c99b607ad307c277af737eeed58a19e2629ff04b4dab3e8eb9a12d3694aee0e482964d480c514cb9d3add3c8617edb7719a538cd68147d1ce00a9f1f82c023858987e329ef9c5b650ea2952b009c7e7e9598b400928224dba8397ee874b30497c0faa7080d4a36438827bb6ecc14cf42ae38387110a39636b85f2441e6dc71a1df787
                  else
                    if c < 3 then
                      0x2d25687289d1045222a506f919260ae7c6dde7cc28d51cc87759a84821929483d4501be712201d426b2b89a4833a6d133ebcaf4a5c3c5aa09f9471636f0c569f27c70ed791b7aa7ac0c46c6d4560e47ea16df8b875735e5de9ee9b39f5e2ff13cc6297454a9b306f247ce82a83759f1415b649349a1a2a4ae1b56add0981cf8c1b08b62051a4927876a874b987e67281e200d2f0f1a11abf1a27723690a53449fc1bd18340c357d5375e37a2e9a1ea0e65d98669432a675ea8f2b7c9ecdb712ee06709499a1d995843d4e41fccc6c5456116
                    else
                      0x49e6e8728e79dd618a7b7a9f363267a66e4f6bb0151efc04a6be995ef2ea2e38053e0d68bd1370c9b9d5cd55ae64c878d1719c635daa198eaeb7c81564c9768f72a9647076182206db39032360ef3d953bae566f6c1958cf0394e55ac423c6c810c2c90ed7dcddc3f93bb63664229aa7455ee6b7dd80ac0480e7af91d31e7301a8785df0996017886bb576c806047e93924ef3682a0f345f123f52dc137e0c80789b4f841c785080c7aab581d9f7a47ef0c0c581904aa3b1529a8830126ece9f1d544e5f44134855b73407bbbaee20ee95f7
                else
                  if c < 6 then
                    if c < 5 then
                      0x1bc5e476e002d8243788b4f60bbd154874f0bd922a920af734a49816513917be957b19cd64c8e47d4547a8f5957a6326b88ddbbdd5380aef1308d57b7774a5741c8b3c29c7e90dd26e9b0e05516641e08193b6a90c43b96cf2ecded86f27bed641f40346d6e2c9b1db61dc9ed455cd3abe607970e422c3da3e0d50802a8bad193426a9c1c0cce858160a7075a73c78cbd268e9de1255a17f1a8f0e2c0dc45595b836bcba72c9021338c414d71684e9475aa24362dd60c3a6590da9c2f1a7ac2122ab8633563bf08e8f2b826d05e2091c5c89
                    else
                      0xa5a364324766c5d1ae68080a499054b2d36a9f663064162338ff235a1cf21b628a44564622a835b41658c0a830bc08b730a43bdf43bcbf40a316fbafde6c019378f7d8384000c2e685f32f22a7fcba04d39d3385a7ad1b9652e187b7d163687c0712d0690107134bae981da24702a256799a95e90c4deb82280246a58748c5fee74334406cc09598347157587441d20e715c93797d18160a050134d5c70433dad4403694d3542b5c4fbc4da69f2842e9933acb0037a2b16e8974e3947c3ae3f9cf7a168c003be0a3681a019060462de1f156
                  else
                    if c < 7 then
                      0xa2e34b18908e907066879d9bb3876f9625450454c9aeca0b9c8af64a425fda77ce453801e6ecf973791325bcc5440b17a68ee9961cc3537d6688745d0cd71ba0055e6903818889b5ce62cd65ce6125ad46b8c1cf5c4041531cc06ce16e8e6c3b821ef5b08d26267d99d89619c2a5d0ec6953a49bcb79469fe42d11f1eeb4005ca2f1de159c9d0ab8bd71e5f0d0e9f4119f921a41d6b8b9b96384c1c24c7b1ba0d5c1064e699067007cc35c868980766b24d5521e7d891dbdbd3c43432e98cdcdca9a18a6770c05a7375ef049691231ccacb6
                    else
                      if c < 8 then
                        0x65c0acb578dfa89356439cd75302116e73bc0c19d3ee7d409d1a510b53871f7cd553c0d56e748f9dfd6cc60dd74f0035af6e81899a938eff3b777c2addeb05cae7a6a8bcb43c8b3314b1f9a470ba7da05e64b82c5bc5b5545aaa25fba0de348431c3031e2188d58c368d5c7abc711828727866ddda84ff31062d0ed1245f1fae1434965cda9011188544b3327aedc2f25a8b98508ce96f659651804b1ae656df1f002adc8550c18c45d5e32093cda68cf23e6cee8e268aaf31204d5137c11d968064fac53ed35774f0bddae1b2edd3bc579e
                      else
                        0xdf55b04c7476ac779a3316dcb9c1aa5fcce7230724cc7172384364bd0768740aeedf5d6651a96043ac72e61ef4d9ab709ec2191ace3ade63ae9148de9170a6daf05dc3536785085b94ae7050a5363b13353e3658c1af1584704ec6f88b3494cb53681d4c61559f476ea33cf36d5a832677110e0026a70aabeb11f2a6cbf8533d0a86be6c7c7abcec509daadbf8155e823445b42f54464a4b0e413415ec2283556e344d996266598fb06321c122d110b816bb14b77ee9521b31a24aa7f238a4437816df7ab6630c5d000c0b07705c0fd6dd6a
              else
                if b < 4 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0x145d502b6622acb6e85ba2cf5bbcbb09f32baf346e44d88dd0d6b671b78bcb50763fc954cefea47e436dd1404a98d2237c8d6e956ef00bc352e307e82c80f7065004b85b01b2f0c3c0a528da56b1019ba5b01e5b2dfdc73820045bc608080cce52f753ecb24de6f924b1e87bd63ec7a63f333849451cac1571c0d79c074f99d3911f4f1287cbac9b5ee2ab63ee61150e3b309fbfb4431b4162394b8eac7e32c35d835f76bc6b7ed44d8a400e1797b59691d0f4bb73cef9f140ae19f4871674cc5e8861416212037236529d0799d2524a4e68
                      else
                        0x92ad0a640b2d398db1ac1cf314a6ea9f388a995ee7e42c2fa4d8d0aac88e69c3897a7ae6da226f596c078d50a91dea71ce945914011a2d87a8019f222df944c156160a225e0cfbcf8fcee2e4f2695a461978291c4554b7db64dd2575934880cc550c3c5c58e1b3726835df0a5d0e72becf0e7a22b9964a0439c60522b4207e0cfc2cd76fb28e621c676b1ee95261be315289e8934eeddfcee504f18262176038c2372d5d5a74ed2a9f77e1069e5c21ea77086684456350b21ed8c6dc998fa84f6838cbf1c6badd46ddd4941f2f742d1af6e0
                    else
                      if c < 3 then
                        0xf38cf5634b7c02e4a8eee740eccc0aa862f01abad7a646aa26cb71f099c26e84fa0e236eed8baadca9991998e82c52e4841b74292af3bb1508497888509de442e8946a8229710af70064c59f9b1b9ef40896a4750329356f98d6e13d4df0af252a83068541505a508b3f4d3c9326acc396565888aae1a4a13c1bab46dd9f5400b047140df2fa66e6e71ab8c816eea66388e3dbc01d53e6429d0b50d96c03d122c107649b298b5f0fbd9d962299852636ec0acdb7772d3c9a0a1da40dfc46edb498abf370c570c36e2fe085f42d62930d2b4a
                      else
                        0xd90adbd2a8c41dd1db930f2dc240818b2e3310822c12f7265a549c6fa99f75236d8ccc8e9d31b8b1a93851382f2cb866c11e593ae3b3ca2bb000d71d79b6070869931b12d42e6037a0e225aa7b95a08469b0765aa47629891051d85eac5e3a8f1b99695b87dbe043362458a15dda63d7a7890aa65ce32bf205eb3c7223a7285d88e082d19cb5023cdccea56b9a5c292d19cbb98f4f2cdb8b29c2dd936369cb865928c717b4cafdba0456b5a52d4813beaf13b1f31e166822c60da573d80f57c9e31a14e8985c1c37badd0b0b363610c53a0e
                  else
                    if c < 6 then
                      if c < 5 then
                        0x29e7e7bfa93288f71f48dee0c39669895c42aab709a438b55308135e0c761e048540f592b5f8a5e38b1b9482cae61e1d64ce307bbc927b577135dc0acc22cc4ef249ec14a15611fb989f186bc49b25327087b5abdee073d0cb08512b9512d39d7da94f330cde1c1d14c0911b6c272e5ba554017af67e98f73e586af3a58679f3832129d06bc4933f00f3b5006b608e725cbc9e01121268e9dee551f01bb088745c0e61714a0b156921d5e4e06c416532b3c4cbc6651076c80867ddcad2f0b174023565b013d49839df4c3f2b09be36f18e55
                      else
                        0x3b78f90b0a6506268636aea554b8decb1317c96eea7c4459760112c5ed712575dfabc97191178dc16aaf352745128746082a18bb374e40040335821b18b50a6b45c4c8440c72a3047241318d420732e4384d2238a71d1446cb2d559dd907349e42a9274d2b49af6341d4b107884755e289dcf2f449c073d2675517af22a02d60776ccd58bcb11158c0fa9edd186e262623344b560e6a208d0e61639c5c04e87e6b43315a873984cbcc43a1a085588f07841cc4d44aed16bfb7b3bb79a9cca92b11a7d8534f19d1b1f1b89e9cde70f5480ae1
                    else
                      if c < 7 then
                        0xeb49336497a3098a0d8166d9b9054e9057d4adf1604fcf34a69bd23e108825ebb1c429ccebbad222de9d9858ae11909c6ab81981499ee42017e0821fa21d6a1915a8b541c8abb2d6c1f55d4d0a806e30273e49cf8b164f4f6b89e08725cdbad8c1dd7a4f3da154bb17537d379f45cc2eaa4fdfb207c64cf2d27074802d31e53f230e771dc7018765c6468238a718aaf118719e1c72b2236012c240f3114c130a37a006d650d13b9eb2b856822d0ee2ccc43aee5de89a94eba954beb481267b3583389db2643a6787f53811b94e866b52616a
                      else
                        0xa191332481442f685244662c32872864f185cf19cfc7546941c40b52f017e236ca099759e4feda5df9da965b9b1e7b83431bdc39a48af30dcc355ef8e621a363458301b696189a3866486e16d9004b474640c9ed35bc846b73970a69b475f23191f0d74eec8f493ef4d708604b67b625aedc1c6b5fd98da95b5549097cc07c4c9ac94a0964e69c50b19d23666c7d6bf6eef958220bc8ea5127c082b778ba561395b64fba5ec2d922e6b116d4938f75e2aab10d52b4740a8daba5b490ec1d94b685f2cddbc0f12b4a2c61020f461e36cfb037
                else
                  if c < 3 then
                    if c < 1 then
                      0xc771b7a75917a22c067cad2218d105e923b085e9dca50aea799bc31bcaed3fbbfc9162fccc9f1c98af3214b61772a4c75ac231cb98fa8b2969260b51ee13e93db81ce39da15ada428d31b87e644de6a39869e4c11cfcfc90298cf170d90709c118bc82aa5ee0b0586fdae00c766bcac82868dd8e31511954ee704a105c30537ed8ee9b962df8e17f9c03493a0a34f5e467057b62f4952c96ab20e19b4d549c89cb61a7ca54f22c23177488318447bce4e6d8e2e58432d2d387d0ee2a262ad18a51a1d02c7e6a7df6d70ea8c619a2cac83776
                    else
                      if c < 2 then
                        0xf1160db0ba97e9e02bbd184609e8e3148b352ed2e0ad1a144c8d87d17789e14101c6b1172821d12eeaad21d29d2584c925fbdea1d2c935ebe5b0f54a2480ac91ac35d1672168cb912d2e91b8354d91b35cb4ead57c995471b346de2032e6b1d43961e1e8bbd2866e4dd191e7657022340832d869ecdf7f21e5781d042e9422f9222c05c3e03c3566ba326989e22f471ca4614f68e834220277a77a70867ceac8f27c0e419f4e7ac786fb539130028d75642897770f6ac1995125b0d8f20aceb511028a8615942289e517943b5bb7373f750a
                      else
                        0x4f1545bca1dc8d70dd7175730029248963ce0034a2a785bc60174110e60978aec0eb712ad21a4431ac9715aee34c8862db97bf2a38802b1203d3764df5591a748b5793f1cc155efd7a2717aa1218010f61c12cd1e57a575045e1362a58b85527cad63a0fed49d619d1cc78e88c2d5f2fe08524a82d65b91b4b3f1dde26074f288732650ccb1e685439a65fc776a39b8dcd57be4261272807b475eb9b0534a8a4b3b2ea91a68b92d3de3dc3f14875e34514f4e73bd4b31212bcd90ab95c1f6e8645118e7a626701852412b12c861eab14c5f
                  else
                    if c < 5 then
                      if c < 4 then
                        0x221e91529bc1627ae9dd1eb110a499b184606215a19951382a051afbd1c0b559bf08023d75e28dc215a5264ac6e0223e652d6d2a70aed9107eb3894e6dcc8b20d69929624d15b77712d80e0ad8e429285ec922adcaee91a2008e1a882351382b821972212382840ad392df5dd7687198d9f58fb58bedb523349e73d15c4787472c828871da4e9c6817818d26a3db8e0b05a7583494f0bad1259278eab672b3331ed11fb803e1a58cc6cb2bb8874c37df2340b88cb894c56885c26294919867a096813c8179879d2da146354e341413b3724
                      else
                        0xbd7601ac30d88d66fb555e5ee68b1670ed9f1d2e3c161118085be41d6e37dd53a860ecc31d4bb0bdee013b082cb71de633897c20ec2befc8357497ba0f284abce9deb4179b7e80b1d26935d048169a2d66d6a08d1e86c6ac2e120cc10dbd4af594becf6cc596b6b4433964ab0f480ae1b5b7b0cc5f8616d82e5a175a18bc80cf3a65180416f4135b681c8b66e863086fed60978cc681170c20435164c32a67329d5ca11e54e5964a94e3c19e7c09914924d9f97a2012626309b916bee3d046f4c73cb13acf26812ceae3bb744111e006b895
                    else
                      if c < 6 then
                        0x7a4e76666441168b909ae3ae9c445535f7cb6c76b83075a35e64eedd8e776cd5a914bc67822982cb353a9384ec0f01e02ef04040ddd458d802e0b8ce24527ccd4598c34e70df375e792c549a3decc4699dccfbcc1ac02caebca433693c0d3461a13726d29054c66e7b973222bfadb0e647399599e1062d712e04f532950b2d00cbb77f3070781a0195e5d8e598885c8cd4e81ec1f8358ed8a446dc18d08d0fbd8103f3419168872c879964045148bfbcf251b3a1e88b1b085c221bb2e141d22f6f8842406e367b2044a9313856958e278356
                      else
                        0xec6ca534af965b95fb6461395ebfa5f94b50201f93ce85fc60d5a7cb180ac041655a566dcf0b377c729c9f68fd4c6e4095eae311b5928fc0369d7621c46c7c98ccc86565d99cec04776ac4e2b110eabc1199797a0f4472daa7040ce1aeb8731b019dc0dababb2f30d7e2a6ad0d19d3fa87459f850331f159386644a4550cd3440c6e415ca6bd83a522119919b01b0a0a2194744c4f1783e7378e0a70ca305e72e36c0a2a789dec0b094e921d7cf4ea2a4b5368bc10d33adee71b66b6adb66b1205e4e29282660989bbd641a72b45cb6ad6d
          else
            if b < 8 then
              if b < 6 then
                if c < 3 then
                  if c < 1 then
                    0x4da170e76946767aa6d8bdaed2995064e4e2cbcbc5dd48e3901df401b15deb6270e7b9a1150ec5dd62452066d276e3a0ad09d680c8f8f7437c8aa03e5a549034d95062c11487d6e8076634dcc6ea9e98678e9b2eb8dfa5030f6e46981920a755f8eb830c7e5f0fe018b5f38083ec04d90b06e98e69a7d9080b3e4c245b7653b0b05752f1e0bbb689d87e559c3c4531a3c0eb996a3aa0ec5313f806c9f1e39b9d3ceab4bee7c915fc3ce4e02577821f5391a16174fc708735302a2654621b77019dc8d5c08744c4ee5220482b51237c885e8
                  else
                    if c < 2 then
                      0x55025bb1d8cf59c1b3629660661e65372d9b209afc16476036336e75767032fefb6b9c1ce85966986e32f1d019292118ba8cec7c64dd6c73991e4a4ca35b839cf09d8f769bedb695279782220d40c78ac9739624eef584aea04fab45f3ec94a6eb765319f84c403989a6952aa9cd2588a4d354bed387211f1e45906661da68800c5e60710959321a6dec2168310c619b348c63acb8b66e1682f071267db92ebf2d9e457c85cb45cd873b55ea10a8eba294422067ad440e2e118a2c9a490a212e52e9180f7a0282f5e5b5b7e18c562318c42f
                    else
                      0x2440dbbcae959ccc434c3268725e805c1f5d7ceefabcdb48c870ae0392072c619ca8635e1256d9d4691205aa755428438441fd321c5a5c56152e45eca657219d6241410bbbc5b5ce26436cb567c94a7f9d36440600957611ab514e3660ec0e3c034ad307ed7de796968ae9cdd56d4c421377badd89e02fc3ca0b2623ba60461eb25fe3a8133cbab5c98a5cd2f2839574a14aaa2f606c11d47836271419277573434a001f049e1a684dda1654b53dd2353ada7348f85c61351d59744bb491be8a09a90f15e9df05f3c2db4b3dc92529e0938
                else
                  if c < 4 then
                    0x8decf979fec838aeaf3111de6576b0e0ec66b73cd775560c90e4d7e1404ed1c92f79331ce20f226dda9b42ea811366ec7e472dc7c1460aa152651353543090c8518341b7589dfb1b703f1aab0b64ec9240dafdd3bcb589c359e6bd0dd1cab077817506813cdb2378fb837b1926274c40d018a316b4c4785091850b5bb7a57901268da9353513f733a5714157b8b635d622aa4e6289ece14042b9a7aa38852e2e9beaf2525ef0735322c1df108c815264b8119f0770cb1b6fb479550294c6deb004d288aab1d78c853b3034a90b88132db6af
                  else
                    if c < 5 then
                      0xbd8ad6a33b28e0b32687b95be9c087923a7bb12e2e8cfe95ea60f15461b5729adfe9492dc67574cccc10e96ee4a379bcdd7214dbced5c548c1d92eb1080e89253b824714adba4267225d01be6b831700b43e1c21858d26bcfc7a7a2b1001e5a7655dfab256409de6d76e408b670abb481b28aa12ba81e8cddfb9171925f75f810f0a221fb302417f037cdcdd278811ed9d18281679051181a36caadd46554182ae60341acc0e082c64c3d72f0066bf75c0344b9b36350896b136b0f628381e8d8310ec032997c4817cf338d266d9fbe19bbc
                    else
                      0x333ebbbab43b47c869e04420d9a1e9f24bb2ddcb86cd98819a7c0db8a7ada858da850ee5e59adb43dc9c93d5dbb9d80af38f2d232956d62d409342cc8fb37f2ad9688caf3b308ed920e90665dcc3ef87c3a90fbb1502cda31564b77b46b3875f1eb6d423007bf53656fca4d01e5ce41253578b148df550839c584225ab7522029794ac04b8a8651fa23b74e3ae43acd65ac88b7cdef45f67431f92de5eba7681d56846744857503ec1a020e2c5db6ff379433467b189ad1d82f4f4518339c9be9e8f2b1e2e5d162a410798ce5d59d79c425
              else
                if b < 7 then
                  if c < 2 then
                    if c < 1 then
                      0x68f8ea3e4d5e2f466eacae8533c4e3c107b4b48898d16292acc7005cdd106d89872a1659f06b57deef03046412d326ef64a26533038530149dcb55b0f12714cb45a6b351ba1150a8e490414d22efa45d88456588b5385327350cc0bd32b6441e50c057d1959a7322189d5450ce13c56f0ec5e20aaf6354fc07ae1e620542b8a78952bd3a673071a1e3851b0e08d53186361e4e9a0d4128ed616ec457618d5dbce11460ac401e2cb95cdede9a977ad8780b85e49586e24466fbc6de6a4616c45fc24b3a48554d183d2c984cc07041fa6a8cb6
                    else
                      0x1a89b9e50957b65a1f35fb4fee61047d5915c4cbce47852d709f3628202377880f8873dc2c8706063a72690f0dd10eae632d1d9f632da8358125ab50cb5f36d1e6f7a7449bd25f0d103d4db5f95c3bba2b6988795ba5477ea0182a121bceea726997584ea2585b3422bc28205b01996b2475db6ea79d4c71c20f0c91bafa5f7512714637d1c463ced778b5bf26127a62d53423111838a6f9f704c2fc4176e822b7b96d6512d080edb11a0be8897418c4e540528e723ab64c65e82aac95e128ef69382b414de0c87aafdaea7356c4d1d3532c
                  else
                    if c < 3 then
                      0x78a435766e285247ed9301e98bbe682b174325fa22d2809c88d347a2b60a0256e2c6aa83b1ed5f27ba491608db6b418aba9dd6e9eea6427ba24487f02b94c95f7bc5557ddbdad600ac28b6ea23d5c14b1dc09582608b5881231d662b292028d4ea551d0b73df4689c8a4f7c95825491196acf39d506f2e7aee31765e378c9472e965df181693e59cabdc484c47bce19a8701c2a0593b392173f2725871e7d68230d7a0655b3483e45c45d1c91259642a598e9256d61e390748e61aaf1bd9d2b5daf205306f01df2f1a096edb2c6a739a4573
                    else
                      if c < 4 then
                        0x382cd2d629335e6310177005d5327c9685839b9d45a7ccaa5ae7222786884e998ac53df840449194c50614975b9a2f1531318ae55b1f5cc42674cc0b449aaa4f7b528b8cd8da82efb33b2290c9f2cba24f2e3ad20569318d2306e232e34ca0b87cd4a02055107c4a61b603c2bb121f1623b162f34ec3ade088e672d8bb1b30d14dcde0a21313f65266d5ebca815306c0cb643cebb4b222d94c7c2491842e21e7655ade00068b0160f294992132119548db61e1711b6151e37252ba8edac1c8acd20611afb3a715f831669113549d54533bd0
                      else
                        0x23472dbcbcd15e60137e1d0f8ce25b8785f2812c1a8d3e485942b30fa4606c54a71d921e13579d20c03820063556da61d97ace65a38120f73138f7f7c69d70bdb41a51c137b41c192d3685c4a06228d8057d1caf041e741b475238d6472f1c5f6d90cb773c8464d2d288c7ac9c52e959ab555ce071c0859e269d28d46a03dbb02bb5b8a20cd574f33050afc9864ba7c7e15677817ca369ceead03c7a1a9609b17c1fc3bbd741868c4cd399bba5039e309ccafc24a42ef0e27223333524e8bd47ccb6ca5854b4d9d5e127cd4836855a9343c4
                else
                  if c < 2 then
                    if c < 1 then
                      0xa5fccb76c7a0dd3088a24ca3df910a826e79ba86a920cd62338f1471f2cb6b965254c16646c32c4daa933b7d97d5a447d86d1d57270c7e0a5be2db9403520acd9ac58e67aa06b65e848db806c8f4bb56abe8f77a244b702b5daa9cb348d9086440cd5def34b096d18108a8b536e7730a330fa3c2877a2d921c64f01862514e40de3d185145722240badfb28d4f255adb6603b416457122baa1c79c90bab4d457c67a3a3a450abc12818d5b095389e6b17c0b3d3c545632a2f5668e493c827673a70f176274235298521622a4782d9118df21
                    else
                      0x30cc74ef2db23aa6d7cf26a6a896b03e371c6e04fbdd368e1432608c07a288227b2edb6dc28da867a39e5e05ee5c96db54d1a5c61019e125b119accea2fbf39a595314f301aa72bb2d0db7133936aed56522b29bb55235c25d4dbc56f5a2c1441af95bca3d1ddec86147977a944744267141bfce5c18425abaa5f3dfa5cca6e6878372df1ace1d4bc25e210760a5bf1a7dd6e04b718ce080a917aa4f9f8a4e4a8e8cd0b7c81a29872c3109b5a032cd8b8f2cab6ca6a8d1a2cedebad7d1c342178d75a3e31db69ed64f6515bb374a3a7c1c65
                  else
                    if c < 3 then
                      0xd68c9f8823662ecdc6c819784babcf56b752270241981de85d77ed9b315f35a21b7847689f35603794eedf2edca48c5c612e9871500167560c21b4f7b15189597b6d2e27c092269c27610fa214d575401fe6344d190cb718be95b785e1d0e6b4520055ed0b2ea0abc655c195587964d3ad102e5574dacac7edc144a477750935a41d34bc1228ae704111349d8486a987275d996c74231dd62cb51386781f31ce446d0b08ada89d0e5cb0a7c2ce4d8746a673ae89576beb6b697716319baa96081c709d64335c54f11c685c50f268b15a1444
                    else
                      0x786c72825ac9a6ae96668a9b0da451c9c9bbd6382851ae231636c8916c9dace5aa936dfc7392d3c94341736d21842570e5db52e137af111763455988438ae49b1ccb136247c5263cd69537fa2168ac10412723113366ec736069e0a672efd6f8cc0a5656daddc69b1eee6f5308d00891644c8b1e885078d7ef84283cda2b9a15a572b330e6a3c860c109f15d69b89b0d2c9dcca3e6292b8aa474af121b76abc4dbb903c9c8fb6e28cda6dcf470bf3aa1f465633f04aba1f69126450a72fcdc3e8dc51e569d49fc639df60733fa6d0ad3bef
            else
              if b < 9 then
                if c < 1 then
                  0x4ac37485ad4530d7e63c221a0b1f26b2a6558d27aca9fa1d7e2351aa651187ac8e60374ecea0ad44c530aef8cd398eadb7ba9a5fac2f2d2bccbe9a909b09aabd68de1cdd0b778afbed4c2663c9f6554cbabc406341db4cca9d5bb53d98a6a93612042cd6bac7eb72360d8bdc7ce3dd718c49f22a54e899f44adcb27349a781c86a3aa601175d97068821970c80bce1c69b7b2221a4e16492d5c4265bbe96048f4078b10268103eb040a69e5d598cd108e7cb6db86435a52ac221e9c9fab18e45642017b8576f56398c3899d0c231615a8ba8
                else
                  if c < 2 then
                    0x9a1e01d38b29744654ce5bd428bb9c136a805cfd0f59cc1c22f0c69f0b1089870a5f21660af8cff1b0ec958c8482c49f411602c8653305c65b242b0248958aa158b06ef01a0a8982d37e5f691621ee38412a9191e8e4348614d9546548dfab33ecad793c6a8f8bc05e2a3598b52408d870e7ee3a418d8b5547b1047c290cba2bc049e93818a35bd6c1331c168a17277306b7b59c0c8cd3764df33ef65d0bf73a9a15eb4870baa413332203744161a9a6843a5cd4b339a4e6ed7bd778f15225e58a579dcd774a9c4c1eeb9d9d84c678753021
                  else
                    0xc076199f2c2cc4c6d1e401a43b5830b4ac9fb28330710d1edf799fe99eca45674caa14a3780e029ca84859a17b0e7c752b0e98e765e6934d6d1568e61f7a8c10e9354dc89177c4fa8f48949b2c109015821304e0946b81d42e791da0baa54e5fd7306fc2f2ba320074015774d1799464eb393bbe0f33c74475f7ea2d097925d259ddd84726e2e998b4034af1d7b9e2d4eebdda827ecb427ac8993697a852cf1ad2f4accc326cf45674301755a607805af1ae662f19b3f95dfb7c3060a1ba45652dc3c184e4b828a2bcd2763b02f0ca2c0e93
              else
                if b < 10 then
                  if c < 1 then
                    0xa809536d866537b0c0c37b09d72d2def8a43b49598b58e2bb4a46054d4dac8b589d85c8ce0de8e6042dd27b60501359637a45a238c97cd45fbecb198d0ba5bd874a187935c86f4d941a22c5d38b953b74b3e31f2e3af1d0bc0159f12548c02a0abb5de208cb53521484cf4631863c0db8d191754f5e0d8f62301e690c5a5f0b9d3c8e39fec33cdd8d91b5348f6636f242af188aa29564dad6980dab102b0b6aa50a6a3b10a5327f59998f99fb0e81f99352f32040003c147932f719416b0049019db752cbade458961bc2cd32c6101a6f4e1
                  else
                    0x1f7b6cdc7e07d3195d4b00542bc793f845ff2466c327697884b64704d4533bbde1918695366e31c3a820adbc6da5caa9034a194e26220b45fbb2aa58320b9ce47361815d05479052a282ec813e3ef4ccdae49d8b02de0b277f9ca4a0b6b687a2d9719c6b97473254fe35867132b55bd8b028ce2860a04fb6132633d5ada7d7ec0d146599c9a63ab8c44363e82403cdf98d2176c7c3abb6a2f4c57babe8cd703219f1c1cda1191df58a2cb8ae630b4dcd4d635e5c851c3dcdec9cc09b09d123733676e0d1e426466938b6097a8c9755e998a
                else
                  0x3c410882dd4a6e382c9190f26506b610fd6f9e812e8100781a57d51565e8b89b4485c31a823ed9c828c70e7e11658537338e2b70e6ab72c9bbee0c3aed180470d4106bb024e77505183956bcad550f13faef962075510ed906cc7adcc2eccad4a15d41dd8cb74513c46e2b744653f42881c925b55c05315dbf957aa82d46279740814f2eee6dd1ad0698e666616429908c7c62b8fad9d68d74ad1855456d9ca0691de48b4d688dc780b99bbca51a998a0e72693ac326312ada8e963bd5f2432ad41d8300a5cd0e0cca0270aa9dc3010ea9e8
        else
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xc578d2f0a7995f46a9caf9e1abc864a24bc8d0a82d119ea962e395d5aa1aa9094e5dacc6660b4d44022f26a73811392e2546ec88c59ba68068cc6e1df058f93044ac83b78469e93c2de1b6b53674a204ea71be305249b90d8d0dbf04f2ee7364ed7d408c7ee619e4b72fa54ebc0d2d61e04eea143a0c02a46189cf02f4c8d31ba3f1f8b10d13d2e2dc75b45541071317ad966c5fc8050f003a1ae1a50275e1890a3063305f0239359150a19d101d435458d2aaa58b125b5fabaa7af369464bfa30a3e5bb176e369eab962703aac482cb2935
                    else
                      0xd89cfa12bbe81ba60dcded0b654cf77ec2b9d9a4563c8652cdb1d411a1cad36e80f2a80df1d46caded0beb2451d60a4ae0b9d7a8c2d9883acc6ab9643832ed587864493a195b67d231160408444618eba4c1bcd6de37d6566652bdcde0a96dce276a004f2d89d73025c28bd17b9be7b9b82b9a1e296c2627a6198870be51d67286bc025ee97df0cc39d7d36529861cca9501d9d4c4d686f673aa109a3ac16f196dc5cdee0a5ec260a527b14daa5e042c0b306b4b07c282eaa6746f40eb024e6268a70b966901ce6bbb8a1c66192c5446f19d
                  else
                    if c < 3 then
                      0x169ece2596a5ba40a7bd8310b15e6aa2c5afa43db0002439d8a11034e64c4205d91cd50895371cf2eefaa95b7c410f345e93119c440ac546d8b483901160980f81260aeacb1d277192840de0cd1f0f69410e8076896c72ea0a00c92ece23869860293aeab9e6ceb30b4c68d6a4d0bc89ba4b7228df5175652b9ee67a22373040bc57059c6d3c3153734276fe1715f9da4d79423608cc47112ec934a340e3ac2db44d44201d2f01d016f7d300cf3b2f8319c18dd928733ab841ab3025a4a6c6b8ab5756f38a2ae457092141e65d4cb99968aa
                    else
                      if c < 4 then
                        0x9cc4c51d46ac080a57d539ace21c8f711ea0b6200f2cde0b2230553d0eabacd58b9c0849a225d9d9522c697dec68ebb4bdbe0ebdcd4b2bcbd1b65cd8b12a8552132e6616b903bc39a47013374006475a622d8d0372e74448040026f89144ea5f5edde278eb2fa23d91ddc9fc8946adceec0af1b5b4a2f17cdfa363c507f074020b018eb30ad864d778bc4410e0aa28ae36f086c021d3b4cb82794b9a1ed1473d7c5646d5136b1a4274b677cfc353ef8e6c1300d2eeda343f56abaf01a845d99444998b3169c39b6a6d858a2541e52bbf7790
                      else
                        0xc0012da9356d098d023142523a70f25a8167df4ab941b374916573aa0e187c3995e4557027be282a99343481884751a2cb67a42a8a9cb811b98b0cfa60c3aca815b7047528ca998e887874e6142821e1cfe2b3e43ecdf558ed528410d09f72c418e67497857c232c092bbaf7671ca47261a9505da0aea562724880d962df1579791521f9e3092c3b85685958319f1868671169597e3800f9a7cb61b8f16dba1877db862073561dacdc6c0a535135ef69d08fabaa6932b62a9485bf8d25850d14028c02753471d632fa8c1e06f16126d9860d
                else
                  if c < 7 then
                    if c < 6 then
                      0x1989d074a039dd84abdcb1114118f71058fa5eb406ebc67c0db0dc3fc4e6f1898a2f3e015ba2ef69c3694d50dfc414543f37b87b224a8bbecd99d8138b2c5574d48db217c80d75b4e00a87f2a13b9aa3146c875bba742a6dcc2c98430591b3fb969903d77328e4464239f484d771f0c378ddb2c6936868e936cac7ecc40997a3c33321fa7c2714eee95f34216c9b7b91edbb586563fb9e31310a2d1539106f02de3a1d3649c16398d855c876f91d99aba16ead00829e30271cb5403c018f12dd8366b025b77ac283185cfc8c09cd47367813
                    else
                      0x33271c80025b5868fc7405089e15e8eb207a9571133c22e1e9fc1b90c1d6049bc22869f396bde2af48140716dba3c0091175b129bf3cd92c39c17db2cb44ed07571798fa8bb71a581469269ee624001b76002397df0451b038f1bef95b34976338cba345caf618892f684725cb80d3654aba7f162fefa89d30226cadd325a01ce062f15f6aa88d9bbd16e922f9643ddfede41344f2e9ddff3756c5e82259037448af50e9001962382840d2b8652c81287722c6114553e0973acc1fabe47975a235d1b22471d92662b1e8f88d8a10b9149458
                  else
                    if c < 8 then
                      0x5cfa9335251a73a55b33526ae82ef5c80d927a42c17259a2c923129d67728d6369e0b61ef088103f8600baf337c97086596e66d82ad4e13f0e076d08d6cdb85837a95f801e1706001f7f028eb1602507345680dd9cb995048c1a694817baabd1bfa946d6eb832ec668b997ae8c1a2573bb42d17e6ad41938a477e1042e222c13ed872c407aced86696a911f9aeb852a8d0118e7710f67e1bf7d1664d7d1469a3a2d8497ac9a5b42bb6943abb6efc795dc593bf2675b8048e5460438a8318a3696b04f56d73b12414909d065f2da959eb1841
                    else
                      if c < 9 then
                        0x5c80e35cea9ed332b56e07d2da7538ed09959a27619f69f8ee2dee898e54c664ccaf7e9d6799c4532d1d0b776e4c52e124b2191b85154a825f2b2a1126de0113ac161bbc148a4cfa21a9958c95e50a8a141cf5167b05001014908423004479954ae1bb06aaf15081372881cddebe27a2f80936e2c26312d4dcd8f4dd599f7978dba4cf07704772ef15f2dca9d7791ca6d67e4fc578dbec411abe921d945d136a3bb44e3de6cfa2b344b8506690d12105c061341280209200b1041e156e7afdd3129b9e9755152e057800f09ac8330da92861
                      else
                        0xcee49ae653074521d698e9ad866a1baa9e42b840919d817622898c52d6b77af63b23580076f1800821fbe11d8ae6b120b89d57872283e19a29704e4075737ad58026d82ba7a757a9cb5df8bf33f5c6ca08dcb2160199750968d9955e1de1884f9c9a66434b4c2d49d3bf3d337a54b2259679c4c359e660e4882be74ee1a807805fee75e0ad47e5aacb88ec469e4d921dc286ad67745064cc9572d278e6e955155ef7e91bc61de957689b81cc03fa3556ae3a655e8f26553f02597a8c906404ae0f477c75b4aca576dc51e5d168b0d42e2b76
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xa699e2ac298e8404dda854f0e134da3e29e9c400ee6730702a7e6871d10a51dba69122318225d33b3b17cf31267c0800d136973ca72434e4f9b2e77640eb8ba0da8bcfb23c2a0c809559d94cc8c6c50bbb017869eb5a7691d2a0c509fa282de5a6b297a8f347805a5ba96988ae2084e742889e8e5bab922c1f0d545766225058877cd1c49aa8ed2a097b0541944e47d8bc86781267706ae9dc56f8ed80cc9a291cd32a05858c452279fc8d3265c55b6a1a57b251945352aaf329b932a9bf5e961deeacb8580e44d95b6ead10ae1022f1612e
                    else
                      0xe398543f1939b525f13c11f49de59620e84a21e381b4ed1d972e65f1fe484b87531f40508f5b6b966f383484c8c17d174681d9485442667b1c45d66b902eaf35f42076870b484697a68f303e59c7168980af2e66bbc15a67a9a3c401f2bf5526e2c6432f362f855d48043063bc6de9dc11d7494d10ab35ac638a70df3bd767b5caa9f764ccacacedb636588378baf4d0065682bad0b1b3065eec5216eb49145f2c6146f697dd68eb576288e42a49b2be5f1dbd2606070e12e6c9a44d84b86bce109a63aeb95f42ed4ab580ac83c76d8f8997
                  else
                    if c < 3 then
                      0x46dc2d329455e5c40164ea506135cd601cc75a98ec33a29c472ac8a6b3cca4fa35133cc91fbf005e05d7c2c945432bc7afa3aa267c9c5f8c37ef44b9646101e00cb3e84cc49d822daeae830fc583975cc17f53e465305e854b6b2ac168e0179308e5503225b60657b3b5e63aecf7216f3868a74b0826a814cde30c0ce21b001456014ac1a1288e2a3a51e6020668035bedc7fc99f588294c4c152dae10b85c981c927c25a4e439ae6a0803a5f18d328d61503732ead982bee46b3afacd5a939876651dc84cc1a6708fd0406fe31b442a60ca
                    else
                      0xa8ea001bf0e1c7b54d93e21ae95d8ed2249d6e4d0c31a9e2f642a92a8e130cba2f2da665b84292b8199db10629a3870ba9b9b09ca7368aaaac6311bd9c0418d3b808334944db593f11cc77ac62944dec48d38307d709fe0ac675d4ef00061aaddca253a54bb99ebba9aaf106053a9a4f11d41724dbb75670f29ae386a88c92e91f13824bcf4e143972573a662b688349bb762aba36b2d64c1de933c3b599b0d9aab253887a7b0fac086ef21a00e72208f8678f6d96751014e2912fab87d6f1c283c423c8178c92cacaae364bc74a02c8814
                else
                  if c < 6 then
                    if c < 5 then
                      0xbac6d20e5879224e2e150d6d1a84d34d900a40a3786100d599699f3ec409b7576e73945fa510918c0274c28d026a27b0d8e151d2aaa3b3705b0fc28370a16a48fcae3de40bd786f9052e089b704525f1e31256a84711af04c70ad9e708d9891d00d86e29249d312e746b496760ea0b4eda1c9277c6224a157d42493f63d2baec3041d8892cee3435e80d452871d047c84408f33eac8e2363a941d4c282011182c213342e64d674abee8108b1b6d30807d1a8ccb14b370f75b55cafc5b6d11053b52ae614fcb23ce8ccc8840568be5a6111a1
                    else
                      0x5e46e69a01e3790b50bd2acb44facbd7c222f385a26c282654eadfde5ae0cae93bedf0a661fcade5816bc8ce21ee170d40d2a86fa891f38943b242d2da4ef55b5610216dcc22392b2edc53ce8cc985c12658427087a16578c408312c12ca8c4912f90928835981ad68009de9ec2f2ad488da5ef2e83f84cf0d01b1b8a60ea87ee38a94a629f71c0831b609130c42862c2ba92537b95cf06accd292288b4707eee560dc204f3ec8199537f1228a284f4a36519c2ae6f10f2b21c81f0e0faa219cb993b1b06c5d5788ec5eacd6b6a16f2a5a7a
                  else
                    if c < 7 then
                      0x3a44dbcac1419b56fbd4cea537cddfc3c05eb0c65c5db6b71a67fc0b66b63e9edd7ec4c1456bd2d223a6ac9644d05ba21f3d6f8696f9bd20f9ae1617ac95e1c8cd31b319e277cecfc13bb5b0716623bec5505c7a372576c451f1f2509a00175235214e652206ea1247ce965521485caf38e23cda1e827738c563c9ec02a7930dba9c1e0ae0c6421a3a4e9b65398f032a8af9bbb387040752c31e7e011a60e224af3149a6752628cfa889ce3569b679eab7055ab09d9c8dc765e229b0b2a5a2958c18283ec00a241659e1ad6e7af7ef2de081
                    else
                      if c < 8 then
                        0x300c2623c369aeee4c2b067485c2241849e5a1c15173390347cedfcf21ee3758dd130cb01d30f281940482152c539d324e75eeae2dd9eea02f9394f6d55822a1fd133a68c36854cfcad16676ea580f626de1e3f436960f46f13cb4c1bac76b12da36976eaad44f6a412d5bcd957a5df044cc3311c0e6424e41fc5e6ea18650989d7d54fc53a6a0f03c15297100924c6841f7009a1a325cd9036af9fbe12229d4ccc26561d3dadb70d8b351eed5396a910886f926e7b130b9c5c356a776d748042decfbc108d6b1f0f322ab61bc57edb04342
                      else
                        0x4e5114040e8a1ebcb572b99751b2c8bb9593c31912a5f3028bb6b41590582cd54b83048dda3e1b5e58ef4bb3595dd652448e867e5185aebd29235bc45b6a77c324788ccee599c88c9b569517523b8b412cd97d8e9ae52a7b17579656fbea8466be5b45cee09cd1a49cb300bac00c5a473f26e2a12f7ab1049135afa87ca8cb97d58fa31a05f64ec63b5f44bf064da2a699bcb9e4b8678f5a4c1cdd9945f8afe217b410aa188e50213ca21ba0c2fca88786d23755e041e3043596c0d0ef1cc89acd72cf1c16d7c13066ef8c83b1ee52cf7552
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x3a90497a0e4b5b1dd896240e7044a365109baaaa5c3e625ea745f589b8d8f06aa889912bac20175205ad2c2bce16ff3c259ecbeda06e001232a36b8be2e0436efd173fb98c1665115937e474cb4e2e9b6e8839b702a05c8eb52796186d4e11639ced983a031ccb699586b428547e622c43543d2cb2557b5bc9aa60d85c77f0e67ccf5361c053f3273148036061d1f8d932b28116bb64881232021351e98d5b57cdf845ac3835ebad2af12180d226110e52e6066e04723bb985b147a9f5ad0699a3a19144c5c2d6075fc08762b695c9f1d882
                    else
                      0xf2eb8a09b72429ae655e6dd34f9559b279d421b28c5aac8eb99471661a7a45e2342c93e3a20e91541b2f075190bf0424a18cde140564501df9d880ef1a0685078e5cf2fd5bd501dd6acade6d900b387541ca19638873c5118b64f24cf60034792e90ccc685628460746bb3a708e2013f49c5e8e0b02bada6e660ef92d25fbc261abeb4f6abad5ce447cba0d80308c19f70334a0858723db831dcd25470f76d5b69cf0cb6af6a98db073757087ef39ae0166ed34ed2dc7954890c2bb552da84bb7928323073ec0b2015b89ee375571e198213
                  else
                    if c < 3 then
                      0xe6208e91ca1e4a47a711edd5c4c300c59d2877c193e8c70c2ac3ba3a25cf9b909be9f4f7ccd59b12f7a1e407e1e86d3858065d77762804de8868eb8d7831aa23a027262d6dd91b150ef1b5ac0c3be2a2f984c23ae9874d3c47339d692df14e2d700cd4353c4a17763a4666dfede362060a11e833ef022e888b414b2f3a407965cc294c55e74731dc93382bac6dc798153b8e8fb0c501ea6e55ee2d3220e1a04f8a03335063ddcaa34ee403d321893d7913302e33bea1e27fc60de826deaab71c6b9ac0f2510868f79ba7622b29f1a86a8e79
                    else
                      0xdb05bcd494905569d1582708765e0c9c3657322156895a5b539787b912f662b8116a67f3a2ea032b09a52dda406c1031a74d703b895031bd67b6120c08ec745aa96f201c6e97c626af8b6b78b299cd506cf0b3d80076516b25474f9905aa325d7e558e7cc665cae7a22acc01489ad6354b78b788daab85ebebc31af23781aaba3257a46cee45ba2a3b2a0ab7f8573b9b953d1d0349a10746887f34ceca32d7f1f7d2d19ae476b1a81b6e181eb9244b4105607c492b01ed4400c48046a1d9252501b482a1b89b980d58e565a6cef016a2684c
                else
                  if c < 6 then
                    if c < 5 then
                      0xa96054a36555ed4f81846d95f652e6c262b3b26f378866083c569a29586976e2d0f9c6965cb953d1bd9efce6b59898857ce13cb2b41b9141a5e1c578173df4c5aaad5ead739360796dd731a36e165169ccf391412bc61716515e5e6b7321f019fc4e089edc9641326e832307c5e2520faae166a95311a1f2489908031cd5166e1107bf33e59e5d7b265ddc6423fa3b138a29b2309271e4bc745741eb13ca64a5a19b5995bba120806f33c82c68f5654603e460ad4ae65394e8f1a1ee619312eca9bd4cef03cf15d3a6181809e5c0c6b6d38
                    else
                      0x7488d44597cb90daca5ce110dd5ef917264c34ca6494a2310df75c625c63cae9ec5fcba86a1ee6d1398c58bae13ebeedcb8112d87596716070a1a66a07a1d3725c0b69ac79c19975e2877b79ea8146b3f8737e895254a070bbed421b03f1343b3339dad18d615d3a8b436ce52651aea2992d2bb7320f1baaf2ddaf5cd319343b2bac27179b10586a361749ea81497bd6e5b9a809dc70d1d67960d910685de33400a30703003a5d5fd1d25f90cb4a2ccbdd65bb5f084252693a1a8fb1d683c91866b4fc32fc5fc2ae78e16ec533cec8569697
                  else
                    if c < 7 then
                      0x5b192ae1b076d098a129d6137cf477670cdcecf5965cd7c1b30237f027f8928476863a8f96497a7cf982c54ea060c68760a8cf52519f35958ab877ea984dcf9957440e297870902ab1a8d99a8a81e1926f15f629b6746280392a06be0d5c0384a5c8d16ced9bb6f933768df782eb338f501f731f1ed8b588855c6c02bc8096b77945e7bcd388d647a29f2b7bf3f030e84e93e63ab477af81e9b8104d0c235ad9e00a8dcf2e758191985ed9dd8baec0a782877a7bc489f5ed2befe38e8dd277a8bfa5a70329b56a0edf3383702d0bb78decb1
                    else
                      0x3ae991443a0d93bba320e9046f746a85a20115a111ec2432f3201bcc1dc96329291693092b9dfc7a710cc286795b21891d32d0f2248b2b6a113c19729cd6aae266f114a989a254dca873dd476c68963f154c1d347476ee9e92407b8516cccaa3d4345393c94edd57a54612b50e50150b749ed78b32c4eaad53801cc33099597055363adfeafb9462d4cad44c34beb9a905f36b0ab498a44e6e6672800c6ab3b2d6418b41472d09c71db4b1ae61e7da7a2feb2027b9d4a4a515c09abbef32a40c5b541fd1fd8f476180eed3c3e8c623b04eb6
              else
                if b < 4 then
                  if c < 3 then
                    if c < 1 then
                      0x8b4796c33410e77e1d2055d8224f18a9a920774c59e5004ed6a14a2f2eb91c5104cb6db7bcaad96ba133810a2d974ecb9cc4d7a53d38f212423ef9e86186d31ab75981e98b22002004b38678135a677a9471064484711f1e05c993ca033d2a488a35921d530c47909f8f5eadec7de500c5aabca4809c4adb9b2973405cf8c8054c3e4a4559e10067be0f24e7696390e8d33314ddf8378a9252a134601b2a11b43b6f3c292bca5aec0644af344e705138cf3b01a39275708603a55992f3e5b024146590cfac383ec28e92de0ee78b6e6dc7f2
                    else
                      if c < 2 then
                        0x8dc463ca3848df34c965b0632528d849a3b181d2593ed5ddc23cd86dd66e4b67618adab7c5cf09eecc60951935e84ee33f39df8dbb3a8d3e0fa9ec70cab2aa39299b41d1150e6ead24d31293b0a9beaaa6cd29ebbe03bb010ddec7935ae8dd24cdc1601634814c684de129d0898a0fce3d4e1036307f2ccab21ca01921a4ed8bb68523980670d3f2dc620a2bc184bbd73797074d691b1e61b22ca50e90384b6ac65f43aa78263d9e524416e4f5092b9278f2862a14e8fa75d03b11627a506282443a1f6cc44d14631326f70435fa24095ba0
                      else
                        0x8ef82330b3f3310a5acf328ac6fb045b34086896d832d34ec42a6306f3cc6260b4c73dd0f1600e85bd2b14d8597ce91dc97588de5e0aaecb719d0688647407681706d87d30ce5a848d7ab6f381921aeb66d204fa57b754d64ea33ebcf8c51b10ed682d0493864d504155178311e53a45858ac05c110f7d34de9ac3b1f08cada40e419bfc1c661b0b87528d740c9278b8a8b921bba92e8c1d4acb3adb7618279d7dbc76fe560f97cd1ac6dbd1ae06e1f954ec59d6c6fd06eca3d861e112beaec11833a2937427ad9f1f89d301be496a4f8974
                  else
                    if c < 5 then
                      if c < 4 then
                        0xb6934098996aca7c004f17d34af2d41624c02944dd5acd021c13c85404731595ec34b3c94e779082a0012891020f2d949856e3ea370c02c0df649106a13d2f19c6260e5c2fa958382a73464066024b21aa7de48fbaf8c62085cec058138579d36cea93821965023822da18b971c8afd6303a19822fcdec4645db8c09eb7ade1bfa1e099b29319ebf0a945863f9ba7ad5cb2f30cb49455fa0779d541081d173c740f364052d7dbab230d05110a301a75b1c948e566cc7a8d0408caa9d8d1c53d158ec540898264c49cfd5fe4cdf2c4a756d63
                      else
                        0x9ad6af9c989a948a8960a3d692a51737c610f093951fab68412f033068cff22a2a8d38f964a532396221b6a5d094a406be3924d93c091a76263c524ebd13aec2e19c96b0a4e845156932886f393a8d78444928167d29081e26028e61ac26d477d26af52bc2928206eaaa518b1e68a254a1423d2c018a790277c684e63cf100331521ab4bbf6cbcbd591c55ae05e674d5ecdd8b306af170f5703c11795cccab5e210d78ece911802f0d342de56d5bd5e051d0ad018f835c6a01b5e3b5ceea3b525433f71c692b7ddcefa19b01526732897e6b
                    else
                      if c < 6 then
                        0x2b20babcc33b94a8a6605c7b4b65db4c6c237b3ef3a66778cd78b62f1eedb10c847ae8ea7bcc2652cc0abb7687e105ae43288c8dc3ab95c7def117c18d4841ac365751c921d916d70e94d9348162e4d3029f97626cf38e28ea255e3c73a6e52984bc7474725d53c13b3b72a4e76d1c44491839332f90504334dd95b470412f27a5e96311daa63c56036f86a5aa063527c20be638a5d950ba0b58ea91ed654b1f61f05811042b59b62e05010b266950273538401433ac43cf1b59e9aaf3c18499e6a8ecd7ac410eee2e9e2f3a7c480e91f36f
                      else
                        0x99c7c196d480e593b3105c64181aafdf4571b45cc6a16ee41a4a2cbe473a4aa8282945d97383829a3d1bceeb05ea00eec9e16303cdaa77abfcb10898dec51cbc40caf2513ac4156fd7cde00f72547c07701b1c7134018ae4520c92124b59ed5a6498d999889abdeb8877caf21160f0ab7b1480e9cbc28a11c2127cb2027059f359892c83df036a4af5395f22d54c0a5a645cae1a851a4867af51f655eec6e5d7173777a0b1c64ab5002624047840725025167bf9ecfe3c144e93ca59a45d434fa7155539e778614aabed1ecd382b67405436
                else
                  if c < 3 then
                    if c < 1 then
                      0x77214428b9c9a088c7d8652b9e2455e602d5178c4978c949c5f1b9ae8bdab19be6c64c4a498568d23f39d5f99cacf1da279a722afccf829d8164dabbc40ca44cf6046e558c3b912ae6b627cf71820e2bb7d65a8b092e4f6e2eca8a042f3a280a3e83f3ea7135eda8d0f252b3e82647a89d701f3bf34bc69b4c73240814acdbb95cc364963c7257757eb4122257aafa61b316c5c4f5d67537c2e3badd6e56d09562055b629770dee3e9f4736200e5075d40d3a3a802e77711979e3b2e4fe499410790ea49b951a87b18cab02dd7361896d939
                    else
                      if c < 2 then
                        0x5a0d68b714b66e05813bcbc082033ac2c3aba7745781d304cc5ac78f6a4d4f9eab429ac45f7c052837f6de336125cc6becb9e7c4ea72e8a56a73c25a50db76d036a33d4e945ae4996442fac392e0baab9aa09176740b89eca3b8239bf4156d6a31a5b45295c4152cb950b0155937d094362b29c9b3943a5d8852b16d08844de0a5ae735b48a735f2a392d204301e29d718aa0f9b77e84c45fba6224ec793a63b7be13ac2716b928181a7b8291ab919741144820cb48b43c1b5a5eb46918f6be066a6f85f67923430cb67213ab62142392236
                      else
                        0xcf748c30f0dd9ad9ae7526ca81d6187430ec1e36f7125a856b303cb613c2bf0730731ee24c2eea2efa4fe8069f64d8115e726b15d0981a49b45261b60daab125b54d2dd91182e3bcb594f166073c8ca14b88cd52a0e8d16a601fa5f21ea6f957920636eafc6515ae1d33188cc435ee34692101ab72ad594595622f114578b3be16c24e11e424146525a7a6f5662a2416c9d9ed505b1c33b608d97cb24903081ed1e67dc7e9ba02a5528a87f102142ed715c98471f0fded155d781aa05340974cc5b38992cbba3485f0bf28fc090c09e34c89
                  else
                    if c < 4 then
                      0xba05e18aead5e049415a9c01cb342188bab10e2f2ed4a3d2175c273f1d8282c1f2bb814ae43c56757721bda01102cd8754fa68696ee57f9c407f3aa61a05253d26115010fb490dd8e8d8e27cdab57ef53aa1d8e9c1f746b058515ab95bdb80d0a55aaae96b405d1f3c6eb64a0a77ea4d358bd9f1cd6a174fdb19c230b48398555a92139ad83119d702d4413c4d6c5a11e68e788aa007b1295475d6e9bd0b9b6b73c8d8e88ba8a20fc923d5869d77982168e75e114138c2e4f25a7e59669ab6f70de221a153b476f2f02cc58f93ac7c9367dc
                    else
                      if c < 5 then
                        0xef436823ca64752a5998816e633bded8f376da55b5d3cd192739a278ab6474162bae4dd74e86f0be6bfada59b3456866079c36585135e38cc6bdae79d4d30a2dc6e503bda515b7985f2db3d36b5e7500e6c84e625f354f145e15a4c6505b112ae630891a4c36330243d697df435167b8bb73ab5934603609424d271da8309f470dc922a7985897b72972c509085958b658fa5f45092ca51b2262a2a76d4d814a5d72ca22ebaadceec359405a5c6a8fc7bcc458e35eb82f62fe21478d33bdfee879221fb656ed4384d8913ad701bdeede802a
                      else
                        0xcb6dc05570592c7e9c64388fdf762c3dfc2f8ef21d2f3e826ba6c64d9a36708f011a9372e180362b29d5485b322db22aeb930837476678deb26919c2b75909350172b53b57de25df577f0cc204ce706bf974250fe17c302510e40827d2cc616cb50dc6844bd286ee5e5795263a969223c6d5e19eb151065ed5db28af1f263f693cf0b6ab7526ccd369f326ed844fca29ac387be48882ed4cee6254217636c9b120d9756e06d3a48d893735529f03cf6445b8e83cd56caa312e5046999838fced757013c8d6b095aae016b61912dd548cf572
          else
            if b < 7 then
              if b < 6 then
                if c < 2 then
                  if c < 1 then
                    0x76858404424fa6134d6246859fa3c6a9f6081e375143978170d682c74772b5d9e5bde84e3af83b337da48621db4e2d8c69e33862cee62d4aa856b6c71ce59db67df93d2a3168cc4ee96cf05770ba8516e756d5d569318370e74050c4469d3d5fc5023949caa74494aef186572a3d3b029eb4e64b5641a13abc1a89d6b974a0371a8dd1a54c68864c0826237dba8fc40ec74879aa5045f2943802cbc0c419b58c3c321747235a0d62a205f66b4ab56980f11ef4d44ab0c2a089d1c5f5c42c27d2c466ac099e34d58734b815b10f499d3ce5df
                  else
                    0x98ea2e7cd01485e7edda5f2c38a398b11a43526791bc99b8c08c7750205bd04c7484c9107909736c0f2792f3db2f7e793efc8748c80ff35dd51f30da87048ddca323af43c906bdc95e680a587b0d4997644fb40270ea802785c8ed78c4edf8565a37fa5e87542c37884402766937437cf340753966e6a7421d74b168f831462d62767ea00d9028e36513bd770dad2605e8e5a63df99b499551dc450f8d0a281e280ce54133d5646540754c562ee5ee3e25ed97f9801a16310562023994999825e865f5917a96296d2c24f38922dede00249a
                else
                  if c < 3 then
                    0xf2e9055f67a258248f1f3a0c332f1a1210720687efba29b8af696c60dd01688e8cbda36aecc3a96ef6046a6ed5059d2a4eb952db032309ced82d698349c6b8c7b91c2af99610147522e2efef8a96f14e0c1afca6c8ea2f682213c0068f3b1605c333183b0bd0f330ce570a821c47de30d592807c401c30a920667cde82c911227c1613b7af0ab7c3c14a2db97ac8d5df5518f226a8100c69c79913b40268cf5611b54451f34d322b34bef1c47c6f4479efb10a7bb360e52df6d5907831dc16065837b22d5861ec3eef223b662b3b83cf3de6
                  else
                    if c < 4 then
                      0xd26a18b36123609cad28fe8e0383ece1e46db265252c22e31a8cf074171ad6ad08d70e569b7078e434cd96e128411aa4d31140b7549e792ed098c47c4315988a574db56856afb88161a6d5559bd9642cb7e4c4e92925c8e4715196ed910835406eb4837ea3f15a65721e94b461799e98a691ac7bfc4215815cf17a5ab0a1ab51e4e12ef7c03e1c8cdc98a461dc84567479939734a53bbfbae398454831d1b3caab831dc5f40824e2e9684164e3efd9237893099a0ba212d535f500b7231ae7576a1f18e510326f94a86260ed967caf6f11cf
                    else
                      0xea71fac7a92a544f32cc2e3b904c82e1e3b4035bd05b4f1424f3d760e1a928e5991dc5335b1181c30cc243a74667478e478ae596a03cc1c9e1d051d639f2488637190b87dea10dea8e2b1b49cab16f0674c5cefc10dd6400c0f8bb1c17dba46d811574d79cfbe05d171e2bb8617e128b00b1db2ada2c3f1b9f17ea6c074064ae8f89e9b343b7485b62a8e8bc1f80a39ad8011fe0cd8ccf577204429a0f139b3c3a8ea2114331fd59d8bf0e6095cc290e88314b766087d08deb323a8940a68ebbb897d632a09494b85140e2b5ec9e2ddb73fb
              else
                if c < 2 then
                  if c < 1 then
                    0x319bded082ea0211a44c1f102cf4c05da5d4e5b0ee6b6dad119ee004ba2915ea418ad02c12d5a3b12a35dc3788bc787454b761cd7a96ee07b49a4c469e427a95480ad816da6608a56cea8caddb6e033c719b54fc06ced35021b7ee30c7d51be1e74672bf4c74780a99b6d56cf2588023ce0472c2b4346884f38c2d9b11492b2cbca8b11b3cc45b957c94574e974c4c298e945b711d655498080c11570e8cb0be6d2e139e636ab1637b98ce8f5eb6c013078ef4b10dd05340ab521b3e88040a0f4650aaaeda76b6be0e854ad43b61f9b7c422
                  else
                    0xd5c50d57491dc0c0107e795ad3931d122c9c938d6c18139912584216e6d842c4eb002b80b1eb9b37b028c950330ba18ab68f3a13c5f30df7aa212a8fc268de23604f81502c5738d2284771e13e6928bd8f2f3a8f9a93e09a01a235a21a382a236f47b2b22e7306f04104606ba4a437d417cdbe01a65d214ba9c9fcd6ddee88dcddb3c5f7e61bb87793d5578b847cc45dc85228d9f445be00950db1b14a348149a82202291ea72238bedc4ccb01de5aa493e67bfb908b4790cd98153a869247646a2124ee54cfc87a543b3e3b190176242bd1
                else
                  if c < 3 then
                    0x66a83964241605f48a383a957a204c41ca5a018cb4076e024d5d40a6e0a54191034b4266c553ef426edabe6d03a6cd9849804d6411f430a36046aaa76d225c7edc71ee7b94eeb6352d3d7838c2c7c057ec94e662772dd397a1cf0c9d81ac7a879a62281b06c62a3e2321d347a0a16cc625a46dc260875754e61af7c03be1d361a33d21c7ca5b4230396733c49c62c9b7c9cd484e3b28e9e851ecbd6f3713357c728d641a8c6a9003e5dee3357e16be9e20a2544c727a5884c088856f10dfb2c5a6a11213b7f0bc3bec5c3131b531a540e5de
                  else
                    0x6574c0cc63461249a7ceb60eaec0acaeddb5a31bfcbb0c05c9b50f3645a94dfb1ddce04a90b314565c8b5480e252ee12a0befc9c4b9395d626d228a585fe44b78a3a14dd5f8503473057fca02a5880d0cd34730d36b291b4edaf0b8c4796fdcf7eb6a69df85c5e44d30c35f1179be26216634ea344cb2244136d250aedc334fd4c280ca350af1041580a7e97924648f4e9b7efd5fedbcb5e57419bcf1d0e1912d0ae10e6c8b9c9d5b883f951fdc1d506f069a29794989b004421cda3014d3e431eecd9d91cdcc27d2a9255d82361486404a7
            else
              if b < 8 then
                if c < 1 then
                  0xc2484d1056c4d6ef3cfaac4ac892c8636a27e9663939d437de69442b31281dac4b2686d91a6b787cb99beb002d2210d06f1086ae6689659ec2b16e41a2aed3a55d0b42c1d3adaa510ac63183b5f2a142a8c73df233c2018cd2192321636d7db64d07c99aeb414211d0b94ec8de7cf7164c75372e65cde2c9b3dc9a94516273a259f3a32c5b4294166377b26db62a6c122a61ec99b2c8f8dc4e404a4eb9835278cd06d35539a7f1427a28c0197c2b8e596b218c03959f1ed00ab68e7e559035642ae9a363e387577d3ad4e4c629639e45e50
                else
                  if c < 2 then
                    0xe9b5f4d9b5f3a4142baa5ca84d20994d4badaf9a5d6f292f833ec0912bb2dd4202d41d6b021ab84bcd5d4c183731a412362668214605a1f2c0b56a4173795f805aae3115a70558e28ae6fb6de9e37ac9e4025d4d9f972a50d1b7ee7d46c9d8614910d99340a6e5be1f09c089094bd57a5c2096a2272924212acc2561489c44e089723b31905347f1aa110cd1685e0aa90ad3dad19084634be8c248d75f5c338d5b4465ee5b006a5c4b60a0b606f0bf6411d9b0b87100f6c5a98a50718d7fb37cd5c2e8c0964b118991154234474c5519fba8
                  else
                    0xde27ae1046a9a19580820b777ec3a5e49d36687a9512a059cef28142b195e2a73cd055843281f38565e0ea06ba01c44dc0f57c17730a8bb05c755ba0a28816a90c5291ed388a36c148d35fd54bd5f01994bdfa9575f724a030329d58587c5377bc62717490988f712313453063369c48e2d6abcf3880352c96e2f851fee635d8804964b92896447c75cc64a2818052c3b6fda8ae5198b00aaf6614ccc84b26cdb52e7128862424101ba566677834f070bb911c4de42e7c10d9d15fa549962f2a3f52d3795433b943a4caae5f5c76718870f4
              else
                if b < 9 then
                  if c < 1 then
                    0x92b450ba9cfb15e6efdda4142dc7b1e820ba2cc0b185ed993c7e89deea02e81803ed60c9b92835c73b28a00cc700c61f7e1601c5b7118efa963a4d2bc53557e082d9488c38702d79f2b02c372be77942fc40b69eb8559724b915b7c2cabc3ee39204386f05c99f62292f06de5e08a34462c773ab0e36acb262682e8e0bdf31851fb24b375c2468a0f270b9de75d10c7aa03533ce612586f6ad6b22ee46068eedd2e898093b9077200814a2caece5c680bc50996622887278dda10d54e4c408a02a2c8f64904bbe2790d742566f86b8214560
                  else
                    0x878a87e3b635c400212173d81dd55ef1ba8ad38dba056545170b38eab0eeb1d5ab5c3b0f6bb4361846497f9871c3a3762fa746be8b30df92a0d3ce0e4e49d536d93c2b5484acb9f379279422fb65035bd33d4f291425594a338d93a979ad50d4afc71cd9b2614f1ec61635b3c7b4389263af2b3aa0cef1c2570e0a042bce8c6814e78a9d0f54064615a91243e77b64e0b99a84f36e24b20a0c6ac0baab19e6d217b5e3323ca7642db597ad1713cad8d387d1bd98c07894b68b61e28453179e721a9c74a66c61b5c03a2ca1af948e2822d667
                else
                  0x1d92c8685f242222a33b8bb404911b1e39f4254045ca4ad840a0cc7ce3a6986322d60983ab6879711f392a5e3c571db698c7a33444341973e2ea9af23f60318a7682f0d255aefec64e7aacd747aa860599b80be9358b59ad62889ef3d0aa3951572a8869d1a8d48bbc6f1bf30d514be96a24e109d095522b53a3b6cef5476e77faae1d43045d4668e817ca4ce9ef6a1538387ccb72781eca3aee770dad54d902b3ae988610afb7b43f008f85098aba1c456c5d5dd0e439ea592ce52c9c246a9d7da67b0801e264e861515b59589ec5ae284f
    else
      if a < 15 then
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x3b76f55b11aac40e750c2eb9cdd44171e16ae2aebbe943b2624ca50fca613829895a6ebc85752d7e5b4b4a6c8140b215732c0333790615ff000ecb04957ccccf0728427787bb788c5b61c3b9655cd484bc54921e35623a4f2526a72770c56a498a1851189a207f54d6b313472f6dc6a9c9a9e6242ed5e92803897778f395a1f4d6cdbc26e09192aa31595b39aa72538f0d4bb39d464b3f87c90f59bb9ab56c50764a8c1a929287804dfd21693931cc72c20e35a85832a3a4655a100a51ba75b7d98ed7d2aba9d599743ccc4aee6ee2887c09
                  else
                    0xb5d08c8a1ba0d2a279944561960e106de8ebdd020d972bcb796a84bc715c80abe687835d9668bb7d721e96f01a7f1caff2761dda5ba17119d291c9df410c3861b289bc23c4699df624e69215e30989915de6d4f01c453036ce0a50ce61111b569b58b25ae0639641cd8eb711c6571a87445046765e9a09d1d4990c38da2a04df3c95ad3683a5d526eb1462bda5b6d6d4bc562a3ecd6368635856d3d6b889090d300001d22108099ccd95c361a0209adcb7545882e76d31761f247c95a742643103728b97acbc561de211527663c460dc0167
                else
                  if c < 3 then
                    0xa68668b431f90328c9aa47592d412b017863ee19423f73d6247ece68fdb9ebc6e88e4ea670c19ae28c7855606797cc85dcd249d245e0068334954ecc9cd2452d2c1e9130001293e23831e8c4c7a20db0a52dc9b495e0d48e8691cab9c4ad37139de18f473e7ce81d8054d5a19ebce234a200cb1c913bab6dbce9b32f3d1f46498f5601dd617990a187e5d5f5e344c7820b02235ea61355ce90ceb7a9cd63c073b41dc68c6ac204cf1bb6463623e122cef022374b4d5c81bb23ce6c85ceb58b8db5aa32e816a641319230c99476926e749b25
                  else
                    0xf3b2793661ba8d5384d8c222465033dd5eca9802bb8aa95a5024d344a11fdead9db2b02641bbcbe1b0590546c37078de2574d4d46e21d56c14918672cd90798a7ef00f2334160ec5f26e67952c574f7731ea8961a2495e16a5fbb545bc5e342b136a8825e365a4bace46238e072a04d638270f4a8e0091ba4636554f41112f954701662422b19fb1c445a4ea572ef3c0a5486ff114b13a43facddd8bd85da29a969f5e59d567a47c193dab6918de162c9a3b490feae0731cf8298f30baa48591f2ce344df6c697430a2508aacc01ef26025e
              else
                if c < 6 then
                  if c < 5 then
                    0xee9008ee4bbb55c9a14b7bde95e88a61fc97881a5866302a1d3176b94311023499342e8e0d2a1e1480ab755190e1f73287822bb9116e8ad5428301fc40e5957090e14c29d52ac2f05e38f40aeefbdd0d360006bb018e8ba34ef322de94a17a3022241dd1a8127f16d5e2b2570733a492841c09d355e7aef6545548d2793c910e98e735366d6e6c6a23b191b2064b7cb675b24741bd5de580c18a3d6db2d016cc5ea2ac7a9274d6a12d1ad75a06d67f92782e85c9d87d41b8a4e9b2122875182806f833b871112af364e0e1a07d9d9321426c
                  else
                    0xb159cc2d0da40f5189de7aa25f924c60351b4ac1892871bb81bae49c0e54ee0a2f3c535d0a8b6099621e21e9bb080ee3a45d51c4b0fc3e4c4cd83456bbc80de852b0b4bce02bc2b31191c611359b94ca25eda837caa8ac8215b29a0e9caaad9f63cd789de8a9627aefcef0a830d79f3c38451cfbd511651793a7107f273b0fa7060716da65aaa849c23ac53d192d02b5896b9341f523ccf1c6b00b52b1b98b65f17797255258a9b0eda3bc0065a90071ed53964e729aac003c0189ea632b89ddc9a862424d5fca6d406ca0373024f18f6917
                else
                  if c < 7 then
                    0x8e0a028f163ce9c249d50126b09942510a880d0e8e68d6c2242179b1601acbbdef37be5db47e9eb945138c053cedec0ea4dea42714135ed5deef7f385a5562b65261e805074b94e044d61eb4fce3a1f550e5258007404907a95041edfa1a5bfae562cdc34c2c356a681753f9c9e636f26a5f31b64911039fcccd42b5b5232313ea4dfa380dc7e93579e4138ba6eb68a2a419191fbb5643bc7a09039422698abdd9272af975e11edfdd0290e4f5f664b9b1bf4c9283b384ca795f7ede06934bbcedb821890a976f1e9c6d1b08b77ae7c1db1e
                  else
                    if c < 8 then
                      0x7da7a4562bc72871142802dadefa8beca739e9e55519863659d9b002a1128f7e9fddf5e0e67c87d3a940c13792f1b782893642bce6251d2c6b1d36925e9e6f58c608b19bfc8384e910e39db4154ff1c7141adda6e17cdb00d0d65e15d2eba320089154754da4192c44e90bae748cb907ba19eada471b9aaa3f9154163bfc2bac3a8ae8900fa87a8342ba505eb6c85a7670a27079458ad4d2ed9615e5b2d541218af64abc9be6d78daa611d038671f22cb06d39d1ba579bce5cf3488048c070b30e32125eb5445a74bb4e9835e6d4d333951a
                    else
                      0x6497d9b65df894304b94d224771d9a2ac1bcce4538700ce7d2c164811a6cc11e424e1665bfae28cada15edf5bb0b493a2dc4c7bae5e64a2922092d9c9b59466db3629d7a4f6164ebd42d2ed891b64a43dc82014122127c659b9eb6689ae8936e9a7663383095d3abe81b5c1f432562d292de3b86848abb97eaa2ab80b2706d0410834e9b0eb40815f5eaae2bcec8409608d871927d352c6833e098cc1331dd021174ec1374e991de6548e45055af8b2cd79ef1cee04c62d92bd66e185276ac1a7e29939e28c89e1005a039249cfdd91b0c29
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x1e2041629107ec4cf5823bf1a2b06c97b08335f65810e06d278e642f7377aebca55af4d74adcb4b805f56912b6c161b5d4b045ee7af742a27a16aa39bd67d14bcd1d7c0af90a848da0606e5aa5c9db5b5c2b541090515545f8ba4a9b2d91808425986cdeeeb0245ca75936e84dfca575717290d07cf26e35106260c96da7e2faf1259eaec873c6cd54e9dc06a85d0eade58b495bb537df83b3966624127829e8b2b51724ada25ed4b648542c19788723d4cb4228d5474b09a12128655704c9f74293aaab478c220670d1f8c280c02d246828
                  else
                    0x562a9ed6df375dce07a131469ec83512803635f7694211b68cbcb44d23afb76ad7eb771588d369652b4e02081e900323875eab14a1185d9af821d674f2735de4870555df2601b69fb2236cd41ad0246b942a8856e1f30ff1eb718f8206e8fb716199b59e61ce13a309e670751b62a5875e03bf8925f2c503b859590eb2f295a0686a16b579d17169cc1fc277b92570b1655c2e86d8a7532c24ef3d38eae5918307c03e83ec286894dba0f67314ba6c2a612ef9c594cb60c37bebcb33621c7eaf44e602823a6d3c67d1f1b4b76950772f12c6
                else
                  if c < 3 then
                    0x2c15f24fb6950ae17a8df6da878d11d104d05a11ef7f4ab04ae344f32726c675a544a7ba42c0d2341928e7b0419092ebf347355aacf96f8a1b6fb2eea98561798ca0772e85828c1585f3ba05003062f7c7c62aaa373cd3f32329dd2daf55dd85e3b54382a46e672d88c7131e703801be2ce126719fb4ddf17149351dea5d1bb897552cf7803b8b5ef05dc9da04a8b03cb33991f089b54983f2ae1051479e4f58a625dfc8d6c768bb11bca059095223718091582b70d579352d3ac7656b30d698803f37bf4ae988021003227b9493c5d25c65
                  else
                    0x3f2311172348b0a5069e19bb0f263a44a6cd46b4fa342b8c184960c5781c6678f6e40b3a76467795fab1559ac61b5d078ec566d47db17f6c8c5831cd3a467380c83453a353cc8d9f46445addac6b376559831970ef63422a09e7c4268c90de16a4154312542ba2288fa9a8ee71319f3f57cf2e3da00e791344c37cd4a30989c9892aa65a2d9f2f8a61d906687cb7455608d6964124c12c1109c75d347d078f4163ef0f1369d64c4010ec3333584106e52d55f9c3903da2cc6aeca002cba4f408d6b33ae0d11b823b9625ea5e066cf0066bba
              else
                if c < 6 then
                  if c < 5 then
                    0xc322f7d91400e04376a4263654123a6540975eaeeb58859e54e9012f8bfa4cad2d7ee4a15290c01f4183179c1a259c3a8c9aa52495abcc32431c6a5aaa3a740a426e18ba446e4b0fb13ee212e6fc9337b1a134d59abeaca4579b80107cecf9c8ddc825df616a6737e3b874f032d2142d7a02d1ef0864d99c47a3d6708073bce88823283532d25d4f881005653404dee5146b34e53679dcb785499da0a3c5e89fcb874dce6e332dc8dc34163310844fb0b63bc6b4b9f3b1c5b50d64d70013b87881d7b8c0f9a38f3c4ba1eb9224c0c9070e15
                  else
                    0x1fabf2a35d5e00e17379d8177b00c8d783419f37a66d950f0a97b5dd21d07d65ea5711767ac67c4012f5d0cefcbb72e5ad2d82ef15e4cf706a485363c1dc79d8c415523d2caf3df773cdd80861c7bfbc8eed095dc62a7b3e791c0912840b0d178c7098de8493823c0739657abb9b167741475de72f5dbd744b913c56c7e9802b105841b5e1ea5cd9268b6258683c1e4637ceba3247ac0ef85a55899a0f7e1929a8f16375a46e08741c3c0c1a8f1c52217a61b10782965a6e534a6d61a9c59593cba586d2068c549a9b5e042c11dc6c53ba42
                else
                  if c < 7 then
                    0x4c4420b582b86c8dc2917e3873637ad1ba79a1e0930ba7cbcdfd07e07a6dedc0256927d096c3027ee01a93c2621f64e277a759e2688c3c01ec6eb1c32b826d0321407d4c5da48d1a0f3af135a0950303e9b189ae623d889658224564744563e9287bc6bcb8d98e6b3ac0614a21ae6e56871e7bba8bb826a124c4079cdbd1d205fb2dcd47546a8ec0719160ccc404ea0442a4e465971d80be2ab4277131e30b8382045e892d5a368bea243611945721b4c9753e4d49219aeb3540806b7b9d1d05504dd1cf9dafdce5fc25990aa969393a6bd3
                  else
                    0x4e832386522508aa5c7a3263b0b994e52912d61aa4b29b836f8eeb4f858fc9a8aebc2752b803e60396f222574c9b064d9ef35d407aefe6590059ad840b3b84688552d19d9c0f6b093f91dc221a668a9862623a29014e84cf30b20da268c0403763a48114e6f61d2253b38e99cd7ec9209c619c76b560ce56b67d8f70160d89615de96b206c6da2c80afb82bad46130519e6a4adaf22c7894ace7c04eb11c88cc0c38563a68e623657b4811984c427893a3b195ea9efe0f571599889c97ed45371ea58e4d031120d8c8bf31b09d3310ae9a25
          else
            if b < 3 then
              if c < 3 then
                if c < 1 then
                  0x2bae34f0bcbc5381c7c0853544b300869bcdf1c32b6c0b4f34cbd25af5dcc9906e262104a5809cc02a928fa77cd1485bda2efc5d5dc9ac70b8ca2bf6c64d18e8a3bab7255eddba286a0d56e331c4ba1f0d6faee84046c4ac7dd34cc708d388fa93c8007c081f54675c16ec00cc5990c3782017391438b1b68495c904932cb568134745404d76bbeef7bb701629af41122ed6aef1ac404c893ab07abbc9911e85c947119e17eee3a1cc21a35fc7eea1810cb4f1c8cd0ee6dd19ab65f1d3dc3094908f3c38276f95c7cbeab15648e569cc684c
                else
                  if c < 2 then
                    0x25f2d636729f92f62da4700cd38483585a1bb3b1170d52eb9f6253958724021350c2d50862b337df8e92d8266b4f42b440ab9ef34e924ec1acd0cb31d711e5b9a542d4a58f167b672662896fb7e5945ac3d4e0f4a8f8411c28b2c7be188b3a1a485e08e1eae171598cf1a35edaa042aca7d85824c5dc31e2c97b182ba0026ddd99d350f0ccf48e16decf10c360215274625e90d16a0f082a928210752dce1ab77e146cccfa7824810e1d1e6e3781ed87b817c21f5375cfce3118dc27373b6764733447d95556c7b49cb5ee6cb2455c213803
                  else
                    0x9e2deda16efca8429ed183a2c613ddd1517b899e4fae39f3a0a4e53e3ec3633bf1afa1ae14d493edf7f9ec5692dad1fcc35105b0e1a665f7fae34cd857276be5ef298ed59274350cebcd4505249e32e72aa7ac879ca8e2a8f469a4296e0a91e86f770c18f6712faac92df588c805dea6d7a26e59e0dd945f29ccd0b6d90ab3b5e22d16eedce528906ec9c40b1f599bafda690925baf307c403349473d4fcf4c60a1bc9c37be76e803d998544e0ee21684e91ea05c1177a64da741f96415ba2fa3264e4ac8c537eacc573ad0b0604db4f14ce
              else
                if c < 5 then
                  if c < 4 then
                    0x40bd0879ec5a63a967407c355e6f39124c30ca2ebbd8cadac0d8a817a1a19ea20541a7c08825b45e17381f4936441dfc79dd89a33d85824556038bb36af324724b33ea79b57163aabd10cdb1f47bc927c471022504406d4ac0e44c2beebc83b43d22f0872d0f5f732a1f86813e2c492c78d2ed2c00cfa7d7d14e5253340477c2adaa9ad3ace8ed621712ca3830b73bc7826e42d01715b14c0719f7f966185440e6b765f278861962988c1e62642549f5e40410fb7e30ad0d3eabf0a6da3470c114a831a84194b269c18af6e376d8cc055e16
                  else
                    0x11b6efb4a1d511b22bb3287a66e0aa93cb4888c7026bcdc8974e9ae8aa869b8784edd65deb4c2edf7909b3cc84e246204b958c63a510943236b8cc39f2741aad5df3424694438ba0f28d2068702d40342cddd25cbe768aa5d1293aecd4c8a2cdd2192d8ad0877ad74a7ac872afb582212ea4276893250a97851ca35169f13381895d4bd58f462ad3363a03a950254a6b8a972e15020bcfb2c6dad133ca9bbb32202a6e990dc56e517c677578e5c138bf0f74c6140103a3c47c6dedd60997ccc5d7aa22e1f8120140d15ed1dbece6c620eef7
                else
                  if c < 6 then
                    0x14ae6cca7c469ef9d2b200ab358004803e9214bf1781e3da6a481795eec572b7559c16a26598d72f2db0aaa5bb3964413cd117987a2d04cd64db646038f89681720f7d84d3425232192f2378ad37b28977258a1d7c0422ba736fe72a29b7cd6f56b9d93b70e68b72187aadd80378ef4f24223e2142f3b7ecd8fc1e0a7a718135432426ae4471e4b31b7215fd0882bb9060d9a099610d9efe5af285f002ac5c058a48bda15da3a42d60b1d348b565935c27b31a00b47ce0bf20c9a1ed1aa60200e1530c4830edc69b0c7595cc1582aaed6db3
                  else
                    0x7a20e285c8524c9a0be4a0f3b04cfc4f996551b540bc411a51f98f5ad036e1587440c116cc2a29ea54bc0251a828e27548b1df703f36795b49083950cd98bc1ee7081150282a79ce25f476204e21c629e19485ef9363c2c6e8002119928d3451db4e44741be202bcda8a2d56b5a15b6afb992f9d95d066c1653736dc0bbbbe57b7c5415f17005cdb46bcc8e0b3cec629ea10855d13fb98e2f604ad4cdfa0d2e72cc23da62d16f5a3415c9f0878e35c911d420e65d279e74de310ce534143bc8d67ae533aa5416793f18a2bab9a3b691f7a83
            else
              if c < 3 then
                if c < 1 then
                  0x16379584b48ee87c45521b55cb7ccb12bbd537254489c30526eb74e28e7aaa4bf23b67b92f76243285ce57738754f0c67cf5edde89aa09e26e48c34115d4e3e8758e2d71c65f1a1e82580ae1d3a7958e27a0aca2cb166fa88012144c0e8aa70a24e347348a1136a77755d1c6b7cd1b36e3733a7cdc0fc04066a1ab0bb66326352f8c711e338bedd5d1310306865818948008ca4780aded0d141baec726b59504bcdd24f477aedb8db38490ce42316333b14ddd96e1b012c621707a1377614d5fd70a8b4771b8e30623773835f1af1d1ea152
                else
                  if c < 2 then
                    0x96e05bdc94f33e41a94ee8b5467426a5c7468382ece0921d0a85a53edc8d9af5a6db8a28cacc9026106ec03901d1b229e1c0a78b208c4bc99d553de50ba90c5989b7128db69a68653995d807a2b06d37f7d72ea26682cc0f861b8f89359c5e24666095de8c39206b7691e78fa5e043ab221d5a00912439b68061b4b6c4cf8ad93c4296d133b4d529bc2f019a39f0338b0aae3503c1144126f5af81758a3ad64474754c7566bd094ca98a334076fc28989bdc516bc2cbec143328c66a80796d5993aa8f2bb9dd66ab7655b272e9097302fc29
                  else
                    0x8f3ef24f015221d933d03b89205de0eb852eb89536100665097a84d9ea5e6815c89c68f08cd617625d153c0ca426e8026a1b3c0dfa862981c9136bd35438f60ac1378603f684b1edd94e8823b1d24f09e54ae676450b5fd68a997e5582ca89aeaf96b71f265e2c8f324da0e1a7072fd4a5d5a3b64196bb4dcf17f2b3b262ae3ca05486cc191360575bd668b29b5116b107a6a44a7c463169b5cd29b6314e8214d6a15f420071813a2659014cf575611ab508c93b9305a556580fb180083c71fcbf499192cf3952c2d152d4dc404c1e0c5f29
              else
                if c < 4 then
                  0x339bd2a00aca56c2a003cb58ab80cbb8185f92e8649f51515af94b4eee67b367d74d2a2af1ce1bd481de6506d85c27a95a841324c353a531990fc1716418e5d7ad7b7c15b3e271180dd81c037e29ec5ec03f49b6ef68f1a69ae14251bbb7592602a18472059a87061807c396a582f535800c9f00264c6a07570acb68d637447da8ca3edc221203881bf1883119cae4687d9a79d9583c2db9adcb20db08be8a19e4e449694a8c7d51cca74df3a5d9d9bddb7b745ade1ba672bc793a9a2faf8d26c35dacc7bf38c164dc5e638c41e515541c2e
                else
                  if c < 5 then
                    0x313d31f389c897a08bca3ea2b209d236f835433c85f244e6074eec4cd6126fa45ad87e8d6b50e6f0e82db04757c54341743cf52ea7dcb50d14f2e5a8d353b2a2e44d82e33c29e79f71e782a822403c77054e52d8c00285918a2a2816b08d298b0a5bbb6b4afa8055a4d962835f5b0fded7a10c7976285d0ce04aa459aec1d2b37408a251dbb1a90f6968582d70ea7bc48c32daef9a1a7047e7e51cfb35878f898d7b528c37a2078e8241af94da758d8d60e3aa53bbac7a75538f92e9bb0491542f10874d55b6234c2a553c6b2a0b96a1692a
                  else
                    0x7d8c9328d00f57449307ad65e8806aa05ea87b3602652538b3b667596e4b6052dc7444515262d30c5ad3a3bcad28ad61d9383650e3399f6684a165a05a9c301cc2eac8408b2989d87c5c6a327f2db56735ed2b032ca2c22dfce286cc3be1ed6361b5f7d3323cce03486750f6acde96c5d263c2d2eaad5e909aeb2c3e3a8ca26c9e69ddd6c3831a3d25ebae02417156aee5114befae1c61c56c779f24196d48482976cfb7332e4491ea98d4a093ed200ab81217afc844991e5b35363e8f2a2072a7a20a295bcbdf00390f56b59ba8f594b82d
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0x4b0d5c1634f60b0e0972c46387cde8df28cbe199ad5d4e5b087d7cd9a6e707979a2eb6af157988bd9b13e29027d899b92a84cd6b48d2b07b8463a9deb2b28aeaf46f34fdb6bbb54c6a6a2da49771ba11e8e39b736f96f95226c2662a6a76aba4d175b5349af58957b14b0363046c1b0ef4e67a3090d50791947d95c32af282a4313185c2d4d35e4f3ae58666d24149a63d6ec7ab166eb3477a0143910cb3b6e0e390a9b263630a867b36401f7478c6492b0e43266c6a0f3a53c41ae11e94f5d25095b6d28015eeb5079c93548532c48f5d79
                else
                  0x91605e3e7d228872768b697230dc9717c4ba0c44e18f8d4939f88e413931dcb321599ea7685249750e5e81ce762a09bc3b85a868f25b13c09596d3330e6814f353437b1cc01c61609b4eca7b2445eaee41c401dd18b4c4e0ea9cf35d91c9488ebac6cbbbce30da0ac47c2c20e205ccebb7d5829340eed1c67a6906bb3587c0a7b0098b2ed21b1d873d6f4eaa98e14e5aa0aac4d9643c3aedb1aa53f69ecc47101e5d87c68259019e7a21b7bc25f2752355478eec77618d98a6e25efbf3862ce081a38ab0bf33e268db030800a8ff3b109a8e
              else
                if c < 3 then
                  0xb9a383ac50398060417b3e9f4947412a7b419ef494a8a68c61b0e2da5e7390beef48c0ce2460a2dedb3b70c5d37ac485cc840edd5960c07ea8930b927b2453b4f4b3e69bfbba3c55070853837a5abb770691f98aad2f2d7c9b07afb62a49be64c53c1ed0cbc19e6ca603965f612e4b116eea38d041dd86514582339509d8b75c162060e4ae932c20d01768338d2011e454310b102eed0a088ea6eaada8a850e2ee5fcc5260c6b3e7271a1c1246e71aad1a921cce7ac29ad20ed15bb3b780a4a5a87aecd208b2252c5c19a517a89c388db24d
                else
                  if c < 4 then
                    0x8ed63c147ae8eceb5ddca962474b34e3abe1ece9c40c4958ce7c0a855e6a7f019ce1aa148ac03b1c9e3c9eaeb276c925600d86cc7842f0dd5e0cb9decb0865a31a8e22a558270ee71e3e6a6370621223902c64daad331e953ab008db36255baf5e81a8c0d623d75dc913c51d9394326791b64c4caaeebe110935e2c8f601c75b984eaa6e46c1260653722b867cca998d445b1f81549770a152bd93d9c2f78cdd32ba2d3e89ea5054994a52a4232a16ebb4ef479f79647612318e63a69a755a37f2589d9ec9908c6a64f0289fcd0960ae1a71
                  else
                    0xc10c42cce7f927283aa64819a40e845ab4cf48825444baa31794f25f1c5043a14f3441e9045ad5ca544ee5ce8b1138367133085b15a27b8e91971606240aad0ce1f6da2b9112cbf0135d51b7929dac086b67342392ae00c58976b0abe36e2c8583289098b74824c3e14040f89024f4bb15053b265aae8d65b73050e3b5f43a67f14a902cf077e7bcab109eeb34110566429eda20e16e7dda738fa2526f883871ca7678d898a4b91e74892caf17b93e1694f3cab5cab44539a79feec5edaaa2c636211c54133575b5672e43b28e88071ee8f2
            else
              if c < 2 then
                if c < 1 then
                  0xa6486449f64c2dfb89574429decb16e40f0f74b90d084a205841da6f5569ab1e4df0ea5804eaf9f16bb44d28cd24e0929d329374020d3131a7bf7864731be4b1188a3b3d2584cb5490f967a9205a99c0763e32b033a406e9d35eb46855a1acdbb63a319ccd8da0152c55e48e30dd3bb6916b6e3732b08adf117e993174e88f8eefd46d2160968fde8af993a25e6f27236330a3301d44ab4086f2d3e8b4f5c432714b6aedf2395c26978be270b2403e3eba58ee71c244809928cd57b92e609151677ec984a9a524b8e975001882d44590c82d
                else
                  0x3932b2a04a3960ab4407c2d2758642023bf78c31abc0a9e0045d6fce2a422a400d6f6056b01b2cc6500ca656a0d872de5b32a063686fcb4ae161e2f0c9d8e84d2e8ea874c7673c0c320ec0a1a32e55ed93223e5da2def7e68b6307743a99022e0f0686018e2f56273b91e810b7ab477777100f1391bc7beae41ae671aa83441e18246ed06749da9d2d074551654084024199b627036065f5e935c201889605b6be8ab2bd92679c42527ec4cce6446eb790b019b2371b2416d8f3c94aa69d191f1c6e3990651403bcc3b396c720c57c8fa065
              else
                if c < 3 then
                  0xa8cd553492980f43f4ef02a32917b79614fbaf959ad2f06771d4c756a0ba162cecb191712b3709e4c596cb242bc5c097c4fb3b3903153f5e551c351eee192e05c67904dd97033b2ed141a59403deb6ccf61166c69f89a0bb49328ac31d1e798dad9cf13c6a3aa5c9825a50eb98144bb88b808171b4f3391a25f252caa94cd4f6e78b79925031b6ec283be622c1108c4152ca07bee7b1bc06dd69612c76c4f31bbbca14e17ce6b4e16a261f8cf4bc0247e26119ba87015117b742328c5e078381ed271b9f64828e914fad55f88d5a02298b94
                else
                  0xf1a903c7572da0a9ee4ba9cc36d3fc2e011d35d3681997cd5f6956a9e451992d6ee41054746886110a71aab4acd584e5946bcd1c6f1a49ad489f64cb1cd2f679406f20c09484a64a22295217a06f4243296e01789d568641be7a0ccd6401cb1d4a24a20d776caa23f0dce168bb80fa7e79fcb6f6c976b2674cc87c9cbb24a1fce9e0f503d1b385ba77f5f1fa8f30dbe17787ad57b7839f7b42c090c56368db696bce6212c666ca96147b26cfb36352c704b95569c146e9147ab3556e8400701bb3aaf920db0c9cc9dd5958e9e1fbce48d227
          else
            if b < 7 then
              if c < 1 then
                0x470f398a7adf230a0e0f1e5e2b81cae86801af594519fb919e288e8581a7025c8a2d3444d78901e715314743ddd15309a9229e3024286db3680b32922408f8717cf257b057b1c171ccc2275a3cb194eae6945097f020210f203410315fe6dbf0ca00aa09cccaf371165ef49fdc7e33e88b50c297cab1123ab134f973ba9a2e4825987435da929494c66c35a45c6536969d8131bed3a4819b430791c372a28a1bce1aeb3f33d03b7c5ddbe75b9050a005e4401172ef34c60d86c42771bb9dc6b5e37908de08dfd26ddfcc86812bc7f41a7cb0
              else
                if c < 2 then
                  0x609051d8a7542f9796053b5207a3874dfdcde32909b20bd996a61c3b1a08527838cda05098fa6d6eb16a80c60d745713de29fb796b4b940de094b4b7788870d9a73a607ab578c06a023f3a9ea08b1af1d0ec325bdd2a965a2296795f05611629955b19de159d0bad253b462b0636ccab484f8ab437dd84f2c7155c234dcb9c31f1d726a88109efb163ce4df2b309c85609fb883c126f43662a2acb0a1ca5156ac599a271566ec45f90dc4c6812055a6cf64364c57776f57424a8e64c78ca494671dc122d5da7d3a0d6b1d7eb85bb0fb415ac
                else
                  0x2f417bef2b9f82e90eeb04a66e74b8b37d73144eeb2f1c8bece0ca6f67f7cab1464281919e105dd44e5be4f5d30de30f0c7049068852ebce5ca52402c0f3fa439f0e406bdd36b89315b6a3bab7b91c56e34255b0ef22a72f0c4322999e5740efbee180e760d74c9008a373a69d8f30bbbe7c59cdde4061894c304ee93c6306ce45f177b2e331b7d1a993d801bb9cbdd32e0ed386abf0f1616ae7639e8da20675128a80d8b6aef91982b5286738ed84c8621e7411917670153130c80dac1184956f6767050293b22d901d55e8d02278e08660
            else
              if b < 8 then
                if c < 1 then
                  0xf30b701f10c883c3120c9bd020146cb07c14027c7508e4120af7aa788627d7c49ac28626c8662d46f2ad64e36f1d7d1a964662bdf91175ad5e4d5de8d43382701b8d1c0a563308e5002d4525e6062de589139e9490b5aa74da4db81c63d8a2bcf0f8a4092b1ecdab4cd9e7cb1b67f6545f2883cca06a42245ea16e5547747b5dafb0d5c41dc9e8f114975c7c6e5cf05ccbcc796bca0e9ba837959af7b34c941ce65eddfe116522f59881469fc990df22cc92dcb2cee75ca50d8b0c8694564a1b5b772e73167188e93a4c24acc5830758b408
                else
                  0xeedd58d297a814637475c4d0f2fd454935f155db450590b3e128d0b9e82e0532a42f16e525c073523edb08a2df18de261469d3e7953b124b2700ee5512f9f329d8744c19085f02261759d832fc5c049e997b50795cea1aab32956efcf1067866671caa70da3beafae58651e27b2145786e666d8cc148d14195d888388e2f69040ab6eab8243082482cb8738d8ba88bb349b59b13851412990b924d397d011fb2528c3ecbe0d64f08d884e48e28343a0494ad86f136ce416329f1e96ac040237632d4c9b59ea1d05d0bca1491e5b256252358
              else
                0x3b88500cc7bce369a91b460783a5d8d16435bca29e1eb14a020aaed9e774e172d56169e89b998dace012c425900347795659a594b8920fad0e75f7a942af200dfbe2ee2811664e2778a82fc777f0ce4a3634f11a107916d1c0c3a18b9fae035d581ea3d9e99a8f98dd92d9fb8567c4372ee4d808225f5d44ee800fdcd89766dcf7c691efc57d4fbb9af85837a89b52df64175c590ee76a0b7a765e12e1cde5ae782cc7bc485f39a766cf042799df28d31528f28d8b7a8eb0f88048d9b2d6f76a9521f99ca39768c2a8e54984257768685615
      else
        if a < 16 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x868bb86cb4d30371a6839ac505ca5259b889583ec1a958174a75b7d4e9c981720231b5b09298d1cd6d031e8b815d72f3072d8bec20ca063d7262cd99baf183486b0f7383a6dd4eaeacdc8fbecdc148423a42009aed92b8a54c8d8eca0471099e5a95a3e5f76e8b0ad6294957225db091ed88db3b5019814ed4c608bd42ae374365aa5005280cd46ed0c5ccf40fa2a31eb114f0a8bc2b32ff2ed0d0d9a840c1e865a89eab4befb93a60174f0fb405cc64a1b89b2ec6625c860c013652319ad4143f21d9c459ba21ca3c31b3ab6970b7534c61
                    else
                      0x86abd05f2d85434a264878d244aae87365a7cea8553099560f35dc94c1c574a5b5c6901b24140780db5e4e5d027b98de7d7b1b695ad660d4a61966d641f716eb53ed60b939368cb042d2599b4a54eb850b1f106ad51f1f55b10115e106d5fa0ac15a019fc65e840d079fa964f107a18fa8630e879479450154ceb6b419e49d9ca24898f8263d65184a77c45256153b1a706de4c5f007857118ce061f25694638618d86bef99c5253ba37e6419779d8dafc90b31139b1ac55ba9e8b7f1b61f5036f3a616067d7a4e395687a217525d75410e5
                  else
                    if c < 3 then
                      0x7498a09190271969581c4b0639fe0b98c97c7862a67c79b5609dd4e66ea399447400c881442f16f207e253b2541f4d1fe3302b6a55f7f1b416c99a5d928108a91183ef6e2605b54dc1d21062104ca8a98dbac41184ec86d006cc8770cf61a1cc5e8afb4d24868a9216014c49284642bdf3f8c7ce8850f6a5983a078fc9952a041be526db79942ac0ec8e160a5857830260161356db29d9091b33a20d67c99b462e17494a3a2b84e71e79139fc363cdb5dfbcb19648d34edb895cc17a0641abd9f118407b28fa90d0e6998ee70db25c6b7bde
                    else
                      0xdc8c2ed825e3019eeba90a72959b762e7758f36c736f0ccf29736731187132f4fb0664ef256f2da02bf48221b09ee58e16d367c00679eaf323e72f2a5fb61706bc2448c9f79f238b7ab5e90860121eca08f20860dd6ce944bb160068817b3a637268a14eeeed76bdc1b98c46562dd0dcca396a75da354b7929ded143c58cca4cc740e066af60b4dc2b0ec15d7428924fc2c2edb5e423b064f0059d1e8e4dac3bcf0070ea546515c728510ee94dec8856d7ed092ea35a35c4c9ca908233210ee1f31795cd09048cc62f5bbb42282ccb31d410
                else
                  if c < 6 then
                    if c < 5 then
                      0xb101f40176d5e5382d7515f4d93b503157522d0a6bb62b74457a9d98401d9d5dd92432cdeecc98939792262ef6da5c2110c8658484d9e0eb3c8357ace590686ecceaa747f7698d647bb4761dc3050b2564718ced71681965eb2722928f3af4279f4dfcc70bd3d717105fc980e0b5cb322f1ad98d4898004490c323ac2ca39f79515779fc2ae3630a1757528cf95469139a04671190d01a76b8eebd94c1e5b487a83aeb11b724d8fb0e5d023d0998224e266cc3d11865198ec4e38d4360e1adf1394bca8e22c9cde3744b7ad327c0c74c8116
                    else
                      0xc55e393879825177556e3332e41065049f163d2d765e6d1f0fcefb6dadfaaade3268148156fbd12e7897dfb1a549740925eac895f22e9f78994d0282a8859588f4622c769ed515e2633104838de9133a9c681b814c2ae7ef07de9310f0dd48b6dcb3e5471f05e73b954bc8434f41fa6078ee311d564f02383d15130850bcda5f260f8c6ff05c4569aaa34111397ef9f800ec57140b586484ab47c5b69ba26d870d30a73c3c227bab92f0af20a8b7092b53920949bb4c1c1249c6e7c76dce96e97b9b67f1490c57a5a26b24a134d566481d31
                  else
                    if c < 7 then
                      0x61940f3f3343a1fa63b672325adb0a3eaccdeaa1c2d6e4ef3afd2373724282eda63cbd5b3046110cc6626a92b31f7adf69945c9e6530c69a8e341e0739647b6798a8a85cf5adf8e7c9b447712c3c40ec6361af1c1c112a19b2b77a726e23852b762904349609d3725dbcc5b18b776936c5a13139ee0cfc1be81ce1bedea80750493c7b8d14d2d9908009f082c1b096e7264c1faee8c437ab6e72dd3a509edb4f17a0384f0c3981f135c00b3cba94745e9cd4d88d7821b6d661714fb2e7b928888272d66a13c796f58e6516455d080533372a
                    else
                      0x551cba81009c466c505a3660e9f384a26b20798d5d95a2c89c8949df705850ee928664a1363a32778255bba347c9abcbc70ce064a875cbb6407d96fc86ed0d4d08a8f3592119c7e3c53a2abac9e64e9dc148382389325651a71e7703f82dde08525b28e853d8709a1de14296a7a774aec4ec9e275b84722e6da5838870df1cf9603870d42642528b28c460d0234393e7def4e6999315bf227b9113b6c05ea019b90a1843cb6030b29266538392eb8e00b51f5768e7aba3b5991cae9a2cb8fad82fae46b34e7a5f1b8cdc6951573964c48a75
              else
                if c < 3 then
                  if c < 1 then
                    0x706785ae6b6f5646d9c9b2dd293e361ea0df414a5b30f00d5f932ae008cc10ae5405800faf80c8f32cc711135f1b60ccf0cf0bdc34d2927b590043d6611b7b8f1159b3808def30f77a079a1b23f0bc104d0d9777a374f700267154fbc9d570957e60797192176fb0ec38a7ea1fa3dec9eaadbe73f7f2f44bd2b05dd91e2c47038407c02311a702771da05b7b8c32a82d6f80c61efa0f690be8a9cca1e3b64390b68e565a1a57a29f30738333b04c1c157536c1c75c0458692c50ccd0e682041e2622a32e1d5fce2e74798a6701183004034f
                  else
                    if c < 2 then
                      0x89133194d64a1f88dee206d3f2a56f851a3a48c795d67676ba599edf2552ae50f047b44d9aba4d6b6370e8eacd6356837f90a4222b4c74728f3c4e7cef0a46517bc9e31b9d72b880ca7277a842a329e501d1b8cb64a31f75583a866bf5d15502317399af69cc06068e513528ae401deceb1a4cd7d1882e2d705c68c25a5d4fbb04001003d8d8db9902f8a24a4722925ab38b11add0c18546f7727729938a285d36ab57510c22b7984cadf62b589b9a644d66beed1444645d99bc6ceb4dba8e519dccc3051e2f65fc6f21f9da1b9b69041d2c
                    else
                      0x64c98f825861241be242b467a49ab42e2911dcc34d6836ac16ac8fbd08e1223f3baf3cce318d85bab7e07c0522853d7481dd7a8b2b5b8f7c8faed92e05cdbb99e5012561f56da0f1ba03a5719de137860e734cb0490bcaacd7b5a85349356d9a5c00b75dbcd075e745cce65c1a86f4d312de1810e64ae557da9c7a2fcc2c50bce7dddf0eba32a01fbb42dd0271a06c79ae33446bb6a4d18e281a28302b7ea1a33c056497f240f4601df50d2cf8f403ac530a9482d5c0ea5b8238cfb1fb0e1354459edc8b77843128f2487b5882315f340ced
                else
                  if c < 5 then
                    if c < 4 then
                      0x3ccc6d20f128cb8d61af616f1481b866920b7fa65f670414b176ea47cd5ca10c7905322b96cc4580c8a193ab4588a4c5794ae0791c971da586a583c0e4942ac373832603207daa26b8fc7569fd80be35ee134c9ca2cb794d136a3b3c2821649d8c50043fc76b0601515e807b15ef3929c6e06af5cde4fc236ee37aacb7b35d481b7522271bbad016d09432b7651f5bcb3929401ba4efa7c4b5c4061f54a78f59be83d6f59bab5eb3005883d4fd70a522cbeebe0f8f7a95c83a60190511301be58bce24aa7766cc6364e60a157f966c809c5a
                    else
                      0x1381ac5de152eebb0b55262e7e3cf296f6eba8aceb1089ce0fc24033c294b67252e1085d1179f87155768e0164cf15596739605c54c670233b626b7120e027e8642943c28bd792c55d0f09e24130d66925dc45339cf86c6850796ad36660902ae6211829fda8309bf406caf52f8aef1cf2c2c0cacf2efd2076c8765477c366204991845fceaf1cee2e405c11e6f0962ee37590b390a115b0ee6cb486ede7c111f68fc130c2725e0702d9371fa610821245767cf6057223e6a56fee022fddd024ea967b6ebc639f6d461127346c8ed103b2d0
                  else
                    if c < 6 then
                      0x832150cb876b1542400ba1bb3176ecd1394cb6f05e4980de63166e2954a67b56d8847e11a948494060b61a1aa8a5feecef92fc09420aa54e738df8b1d408cf90e8741ba5fc73aa34a62a2ae6781c1d46a95b22015b8e28ee43a354617bbcff0cd50ad98611ec143d0094b1de68096bb4f4b4de20645fc0f9e9c9f07824b566a038ddd5493cc75c1fcb7253c1f592c2f5b74742cfb038ae52e708e794b2c7f35c4e22e779eb69b89966f23c0d0ddc9edf0ea44af9c66b5f6dcb62154c98872d60d16c81cbababe2689faaae122eef1c5b5d58
                    else
                      0xd5fa189cfcc9b390d487c541e367f64ed36853a7d08c17a4c4b79c95180ae8c3c5db0ea35073cce8e17074a5ae9568b23a9454a426cf40869db8e2ad108f1bec9c8708f9f67f5983ba86ed1f14ea7745d2563e62cc83a3293172d9c7aecaff05b42be1e695ee5e9090d226204c6378605c86b6bd9fdc29864c47d48807ef64467845016ad4e195b334610ab292b2653a8f628143bbbc6b095f4986887818129ab9e2046c65153de89f157709e979b277c188f0331f9ebceda3781393c541c32cb32473769c66eba4b346f3958f76539fc811
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x2c74c33ced10380adbde0d7871e24eb9ab390a115fb84cf2480a973185e61404d61c799932a12ddb0a9ebb7078761cb69ace536185ad4b50578e65a84b0a903e1e80a6da1a79de5b8c5e655662125194b9281730593496399776eebf352d2f2d38cee2d256e191d190e8a6aee100c997078b06c02b49160f49dd9b2eacf11b5c8a94db1a60dd4cc14a03ddaefc5cd77010c0a9dad1f8b218e7d256d5477c2526d0d14edb055df8660f58b021880258c3020756f1a0d35b839ad4090dcc4bc5de34af235031d5ad14e84cb3395ba6a2c928f4
                  else
                    if c < 2 then
                      0x440eb99aeeaf7f2dc06e05123c3828eecc4b157f00aac94dd6fe6fcb38f3cb1ac574779f5352c5570f115f7f114fc77293c4e7e8104d972394cb3a8c58079a3ba84bf314ad4739e16d55d85423c9e2235e1586adf0571ef39c780fb9ec41ec2366cc41504242437b093c21227cd5a5919ad016c9a0cef92e804e7871d07c5155698d8602b663f712d06d58c8217ac9cd6b45d81e845485b3c68f7239df20af4ca2a6d2a794347ac0e0391f94465c482436697ee79bbd5f8890f34c5dd4f1fada71ac8bc669f3f2312b526cacdce4400a3365
                    else
                      0xc9e61e8710ca337534e4bbded2d87992f440c8c5616df2430e8628241372e844ad9e686fd5b630c737666dd47218ed52606acac0d04b98ebf2600bb0e50d227e8cda6d03999e6b6c4889b44047abf29c6c5d8840a4ad2e7e974fd116dca4339355027427b07074a01d4c2dedf32732baa2a33001f7038300736b337c90b224ca31a0b7a18d8a3680b6e11a092d759ae93d35c759539f0dc6d4bf88df6001c96a9cae33c09a3d690f5ba4a65b19cd21565a0104cde4da0436ad1f735b964b68b15a3a5310c0042eea93a25896f26dca84311a
                else
                  if c < 4 then
                    0x6b5d45c2bcb969696825d0500d55402e45d8b75ee0c68ae50f8316e0b4cae864ea7acddb656054aa96d29e40d3d58af9eca3b6365f2d11305673a8ece77602d8bbe214069932cc8799768a3d61c6c03af9eb59f99f5f37c74e20e155cc8b94fb209ab4c8fc9f840362ecf91cb8d7390c5e7306deaad4b02649733ab88c10d2a022353009a02c319ee6dbb705359ee6c827ad65d43baa1b83ad076b5b305cb55c4dee92244a7ef9a67088f539e9ad7d3a2152dd9e2d128b99d526a0a94e3aca266b1d1fdea91f3a4576de828482d034cfc454
                  else
                    if c < 5 then
                      0xb13d697e1e2e8cd99a1601a4cf00c327ccbc94699c824bb81c673c85df24a38bd02e678e780cea25d832bc7913c2f285ad85de675b6f1e9b431657460b481d11e5fc5e0a107dd84b2b35fa1f012e166858df5c34d1a74716ad8b22a62b557e5953536ac6b1b54fa80961c1329c8a79de272039237ceb405797a387385db9c69a696907873b933ae449a256c6b8d87165ef44896e0050785c10f1876cbe2788dcc996487429628d9082976037c1a07f21cc334d6ebed93a0eb497e125a46736a720d9a1dabd540ce41a281c7cccd2322a7ef9
                    else
                      0x4159a4680413b698c97ce29e8dd7727ba415522b2d2b208d3d042dd2ff39a083aff138f500e510159c60b1b9a9376cc20edb830cf76e28f47382faf94cab8df1daca7db32f8897384f5a3347147961d602617312e26ecc6f2b61f3b0c51cc1894904dacd54862e4f0237abf1daa100a98901288a7019b2f1280dd30c782294f436827eaa0c17aa09d8b48ce300c209cf4ea751ccc6af76e3b1196b8a7dfa276b1c95bd1ee15cd18936eb91cf05f2bc977342c709337adddab6ac2931f4a9e82eb5c447702a429e27c71830303c37a3487a1e
              else
                if c < 2 then
                  if c < 1 then
                    0x1031161e0905c5a170f0dcd480c7fc798c77a13f2cb33da420de87e7b735d566a685d19f5b6cdabcc956f3526e34821df1fa34af74ce8abb5de84c088d72f5d97e87869f138234b26ad2e5d00b2a16a27bb9597a1191065b61cc2ca3bc1f59d6b5c20b1391976083ad72f4070096cbeb202450bd9f333b745ca345a461380fce8b2f8595d32d2647676d224d5e0d011ba0c35e7ef5673780baade88304e9e577be2fecb947a7af10087166da57ddd31aed58802b9775c75f873185f8339d4c929dbbde6a17d21168a69a606272df0fcadbed
                  else
                    0x51b41d6f852955fd2c4b6ba10ce6440fb8d77b32ab5db7c0473527b5c6964e86666d876d4c1e3b36d0a31483e4b55a377a802370815c328af906ad036b146b3159eec1763487a315aace4246d90bc20e0d00635f81540e21325595594f7b428da3a097b0be19be6dc52a33b278f6a9bcb3deeccbaf0ba637a8b60701ed2cc7c65e22881fac265a5a3384beb7e2826256632d8727517300fb3a6c4c6342e9ef26b41a729a166b038a0407ee9a569bc4f2b7be9e0664b11ec1382246e45e00db655a90c87c6e9c07a0eea6996f5941f29511e9
                else
                  if c < 3 then
                    0x2f19ebd00e83d22aa4e57af97014c72af36d420bc68467996898ed3bc3dd5bb65a071c89e5e8418fbc68f10e8697c6c232900e987072936f19427c11e667ec15dcf5592233391dcf121ce942cd101aa60cd9df09b9140e09322b89399e1249ad8094f948bd89265da58ad794722108b582694245aa65fed6daf3db0b9452d515af493351555728c62a05369133ae90710547714efbd978eb748100ee3066d83b84da58547310ebd01dae2344c764ef09ede538327f2458e660f0734ef590c26a8b1c9480e4257346294aab0ceb469be9d75e
                  else
                    if c < 4 then
                      0x29ff04952df3cfb157e98818ec37500b20395e4b85b02e721e37f0f2698119645b7e4e813f40375c5dc19b12cf2c83746a56ed032006de130f494e74b3c84dcf4efc712aac2ddc8eef48e3d960d365c9b730c17ba7b1854498cbbf66cba4b1409e178fc695c97481084750dc5aa1d3e7bb9b8e59fbc73b4614a15fe534f4e29b1c27236c67c7817a07f92673da60c61d4419c4693674cd73089af5809de7dcd8ca258f4ca5b1bd1de73a12cd00f611542d08e912c2c8f2c5124346c64d95f3000c68db7ead04ec6c990f7d7698be8e2dbe34
                    else
                      0xb127e7376d753b790ef0ad2599e40576a36d41b4bb077ac78d0c95e44786306615392a9ae62e4a098f29daa4f5570588db03ea07a4a91443c2f0c8db2b01ef93292376f5b16c7b1b41820a72a492b8c948053dde09c31bd41e32e4a41872ba569624a8c027574480c8f075282a7e07deda60d1b59e79cb55c370e5cb211d86531e55cd0f08d7b6e24e2d572e4639344e8a242d93b37706b606e10e5bc310211b598d7ed06225de840db7d78109e4b9723b55d59e281d560826883e06807d4096afb4ca5c74b3ea3c058c53ea3b27f6bb0cc7
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x1874e48c989f15c4af1f0ab6a45773e460373157d224204453126ae991cccbc52fa8dd83773830e07d370663bc4d02686d68776ec181457584f3aa58615b50ba55af68dd64e395cba6201c3adec142ba51188c75b4ecc34b32e633bce6f26cf27b53fcb5f886f0c4aeacf2dee0a358274cbacdeabaa2179d841c590cfcacb3cec4be317c3570c0cb85d188a853e05deb451223580e9a7da38b44f011c8f353bcf7c0a0661e75d854a0ba4eea21ddab19c83ca63660f6d0d2246c4a73408676cd57c0dec2763a5f3519bed99c429e53beeb51
                  else
                    0xedf6e124e251cb743a4b6eae4866a64d51086c2b6a7752dbdab7295d0bd5e8e205532d377af1b9aae1715803408bab9bc9c169c41ba03023dc78fa7ba51e198047764a594471ce177870a0688c0e07aeefccbda9048e06d4bc1abecb96342732d23ab0b26bee78e1d5ccbba13357dcbacb76f0786038fa95e7adf882fb7a3ce33029b4474ec0d7d2a11fb68a63791c1b4517c21b56e4c8e4a25b115e2ae3ef87cd60a7bebbd6b4ddea70d3784a4dbcbb42a2ceb0c95960981c8a38443945a904e7b8b59bb71b119cc7d01a2128fdb4e80179
                else
                  if c < 3 then
                    0x39311695a154621e6d71c666092259448b71432b06ea89c530b41127a0223afca7b1d3ca8638a874d18bbe7663f2c14a3954e6c4daebbaf770939107877b57737760a22aa3b6abb3eb3ce627332fa91093bcd227f2f3435c9d1f93249db22ec356e9685b2a26334d46d9081ee6aee95b6e475e8e4459bf3ba6712a68864969a0ce0ae519010109cdf74b957d62b328e01505280c6bec5efdf70877b7ad497ad3ce29e335f2baca1ce23a01e9c9c30049b8be2ce76ed08c6a167c4a644e5cad48aaf6d3a083f788ec1177cb38940df13987b2
                  else
                    0x85b5852734931ad838779d98a69c21721414cac004ae6d66c2f1134ca779c7ce2e57a636ef9c26516560db88a550670a1677b21151d088086f23aea4679e5bc4ec19100cab2ee474b27e0d8a699a8424e3811407adfb5b80476f322adc4fbd8a1a886a78ce5690480dececb8082065bd88e611d96aa2c6585b8a16b8abcf5649ad0151b600ab2f162166569bd96b26a1681e5144de6da91ac8b058494ec8f472fe02174db0108be517a6016392b1b76cb48deed998688ceda9bb966871790f2a1cff349eb58aeb1168c02c548a8a2155748a
              else
                if c < 1 then
                  0x9b89709a39a1a8545c93406340e76ea38689d0410cb63cf5347c6fa2e3aecb5b011dc81e48789788cacd59775db7be989babcb69befa62f2cf365b4d705683072aa48eac772e80ae6a3291d016e538751584ae1f74186a3ac2c09825b10d933abb71d972cb824089830696932bc0a7657acf4935ab559da9463ec8b4f7eef09c5ca602980b3aa32a477b89b6e51d83db7e2663743b4525837be2f630d2cceaad682005e70ea37912156e530d838f522ac3974df38a83d8650084a38c153e50d85d19c2103974d8e95230770fb761f45b15f2
                else
                  if c < 2 then
                    0x5c1691bd0d2681b34ed56d2040a9a1e126f8205c5a9b216c1222c46f170b391ea1638db4ea8a6d904ee294edd1d2682779acc3d1b9c99d8a9cf1e7cae14d80a4d41f3a3586c06b649f5928637eb3be5e2351b118b154218773c8063bb5c6709e826a118d8f0c405d51a3a2743537d6f348f0a0962a2dce7364c274cd643253636b6d971943579a4e6a28e652d0eba04cc5eb90ccbeb7c8e0d9c2e9128b3e7467c5b30d361fcc48eb1c365d3b21f9a998776b739375ea30cf0a92266d8d81c154d9fd9a9c21f5c1c4372638d41ae89095ee0c
                  else
                    0x805d0c962b73b077e92b815f60a0b839a2042f6057cf1902bf28e50d87eca6eddf92f3b3e2d3bc56b1925c7e46303a454b3061dae27a5b7492053c2c1ca10430d6df1c4695bc41923769ea551b45586ca5f0a34a2919236a3c2196730dc953af76cc03e942f0b53bc49270e789229686d692f34ad9e8b57a4c79da98cb28d68b96c712390965c3462b0223be63d694ca1041edb943321fa3758d13dc83579e11ca65913c8684659da0cb6e4729b9e02435297bd63408cfcba5d1df148f38d5668474e7519badde522ba2fddc0a3ba1780ee7
            else
              if b < 7 then
                if c < 1 then
                  0xd87c4dde491cb8c2f7e800d4e63148b4ed80451667be3bdb17692eb6558f09e3d0189a09a921b7937e3545292b99ac86ccc89c3ee7516b1ca71e4d495885aab9cc75e80439718b0a62252a9ef52aa6ca6d66b3db32b26fa4824482fc0adf36a11089ba4dc135caaf2d7d747015a84c8598f80f7e05981068cd447bce033b436334374a6c3f963132796e21acd768ddcc132869c4d740e339e9de81cb84315fd852888ba1055d45c4122ef579606e2898a38ed6d813897b02fe28d715886c2675a2ba8b9fcc86a348d13b9d904917a692c89f
                else
                  0x30ecefb6a706ae07409187e47e9f2bdd29460f7d963129ae084c12d6098f0e3caa182a5c3b4721a2a01cbc0a66b59a8554fe5735650da097a21396ea9b914121b320754f325b3064bc010e07302340ea4a7078823bb03070164c1d9878e4e0ca13124908236c5db1966d44cd5f710f407be5b4b00516052db53f26553e1ede1d09e330d223a5d7575718d0a455b8ab4c944b97613ecf4929f8008bf46ae79e7715d49eb2470a0e4b0c79bc31993068830f5bc0250ac25d634be6a6a4699ce8e882e78041dd0bcc92316bb85499cc6e2ec385
              else
                0x368bd975c259b142a976d44bb213403c8468d0a59d9854602447a4750c88be5d46f041398fb8d7314d0a3ded82cebad7657b9470f0de05d6410de8b318019d0e7c461a1314b747c8e2d785d174546082f7040111574c66515286b5e7d834b96d5f70bc1c4b2316f9df8e264e778dc9b023530c1842364a4bbcec24676bdbb397b84c7ec5549284b8287a9cb2faba7b505e14473a6ae775885911836203a3050ac35c111a1ace141ebb44bc3d49d7d0a2a295ac7191309935c99589ca542aa9c1a1042e0fcc2a319a5a1ad886996580084296
        else
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x274aa452d1951662e68bbca7f0e3bbb201bcd616435a8b206150b138700bdd4d9eec551d9bc3b75173a2d854f9baed4c82d44977bd4a1437a7482dd50a14c103218296f3197aae100d86a69b855e5e1553ab23e4d146f850b982c0278a6448b4e5aa87f0dac84aea955cad1d9af99a4a5b4607253ae495398b764c835ea6553dfb0c1caee19d1f31870678bbabb0796e70a3795c0837a3667c74b1d457b01c6e7963bad590a319cd676baa515ab790f7a1c936a8cd6dc9615bc444d6913ca6356795ea5c4a786c1be2705700f3ad4c3287c1
                else
                  if c < 2 then
                    0x23c6f14d83671e56284b4a2316cb30b341659b8e29f068aa91566eaf8d7252d4dcc53319f1f8c1be9be518dcb50288559caed1f331a539e2b7b86751b1e05f5a0eb9d606fb032a32c5a33663085cb9f0b10036f4b9b07ab56b84bc7dfa9913fbb27c8085041a6e52c6b265d7ae4b029094b58031c9b07b6cd8bc2aa99ab5a26cca2d9d4284b3ac2b33a47872368bc1cb7aedcabf25ce15dbc84213f04453e04ea5486c767a91836b2a54b33ed5060cdd60275ec968918bafcaf25b96db3a6a5be380ef732476bb5b8f54ca2b19b5498023a7
                  else
                    0x8336cf9c40c9f1e4ca58385cb7a56e072be2a8dd01e784e27c655e491cdf3aa037b56739e3a1d61bb9eaa49c5bd33b36852cb313c6370294b57967c594c90e5684fb057a2b24e40e7d0531aa30257755c955015c1ed8901eddd4247df9f2a909c21e88ce65492c2aa861997912995fd7aa2aa9a3326b9e7447be61da5240b160ba3ee35e644951c7bf020e7e5f0d85f9973ed902660303921e0e7b6059c665c312167e0812a8a18ba18583737ed6ad16d25c4b6a316770de4276875102b2a662b51374aa034227bb8f7dad70ab8b9763b9f9
              else
                if c < 5 then
                  if c < 4 then
                    0x961ac5461f3a74128b32b099939745697db99b9a8cd7ca58ceb8bcbcf3ee61591d6a4eaaa0fb0242e128c4292ad789607abe9ac2d1a9ea9a6559f20c7bc0df4f27f472c31937a87191b164a7ae53cfa28b8c4bdc6e0461a04c7bdfa720acfc2d2885f66094615d58ea92a91e99ebd4d08221b4079bed2c96b8f364910376b9b68133760f0c69ea501ce47c1178cdc75c939797b0480362674836b3c96e3cecb00289518e50438655cc0b8d9b9b8f7cc4704b81fbeee2d3a12717a9e444d78b5eedf6f9a131278282f0cf5cd565c1d497c06a
                  else
                    0xda4122227ac03b4cc1ba0eb761bcd8c451023903b8ce9278708a3a6b4a623a01ac897bcd1b7d78a15a0205e083dd91c0adeb3c16b0b3b53075491205cdf2d6c74b0f87c7b269f41844abe24c20deb8675cef6caf3d9365ec644464cb498692dfbf7cf8f22061ce6d8e04213b148c2acc36c6ad5b438104ee699e8c19eace54ca58ecad441658737861569dae02b33d8e097ba28f04ee6f8595b322de89a39f682200e3271e52c16933a540284cf8a4670d5cf5ce1026151d96a9d6cb3cba807cd8faba5886f9e90f012371160ac051a1e62b
                else
                  if c < 6 then
                    0x81aa97bd11b83a611991463895a9f4d11a8a2f66e6cc20c4a1dafc45b8da193e63d413f960485d452abb9a490708453c0404dc3db14c3238f7256d2e43ba73e68226328255c4b579ab9084cd1eec15d2170c3f1637652f09835ba88c00a743f34294191f837c3310c7aba2add2d7361e86e98d711c8aedce3438e925d1c54756a9adad54e7bdde1eba46cd20a784ec2c2ea9495ba7241e500ca9343707c7816f8d8a4dfbc66f38555cd8c1eac9e5f06810ca2eb89b085d595ae2ee59385a0a4e7d68c98dfb7567088e0a80020379a16f890d
                  else
                    0x6495a22eb685592484494ae80b4061a199a54155e8de22f0a0ce120fba8182cba9903e8ceca5e1690ba3deab890d2bf91da1fa75d705bb224777786974658170ba24e18a29da0a6fbfbd3675b1df4450b8a43cf1b8a30456e36bb11beaa235d4524686057491a23a6b68a43563555a8c214221c8f915adeae5ee7a732cecc7b20fee2b81ce2ecd457744865c54e9247428260b51fc223a79d5302266f0a07b33872205ea22b9a6804d733029b1e858a720193d0054dcad32377868dc862866206f74de3ddbc21f149adc0ce550c8b8e01937
            else
              if b < 2 then
                if c < 3 then
                  if c < 1 then
                    0x80fb6579e35557a5d852e8c53709b25b3ef14e4e687d571bd0ed9e7d456dc875fb7b92da65c4e5b8692d7a25d0c025152b4dd4f023e912c86c245d64815e0a900988d1c3742610f014da737a7ba282fe87877c0ddfad0b1e09c68a33465370011889f02ed9463fb1474020bb7535324d4137c934101df76374ece26b41dc8c54a7736662d3c4a45f4d74d756df93c6c7cdbede651afbc2eb191559b7b7308822bc04628a5f2cb4dd327d8c5073ec2140c40f3000cde18a79a0f555088fe62d0e5d401e551f3144355f8e682716d90ad6b64d
                  else
                    if c < 2 then
                      0x5d87447041d7cb80dd4c812e69cdf1220ac6b515c904dab437756735cd79954194cb13258157555f0cb0ecc644dc23323d1036cf7e2c8e23331cb3ac42b7d8286de859db7cdce27a9523a0ae495968a9081b4b4af0d9fc4afe6c78fb530d9019ceb5043b615e051e805aee7510816544611b775a6b64accd15cb69ad779382143cd222d54ce04a6a5d3caba2d6b1b21f0aceadea1b3bb8de4465c29ef13a68316c35004cf1ef278996bb57ac3607f2ed5b4d902d51b75f6a5e2eaa6b2025bd76c4f67b52c0d5bdba73e8ad4fa6cb9ba09ea9
                    else
                      0xc834a4d2807cd342fce7cf3ce0602dbd96a3dd4a8d0c5ed780c5a999b19f198b8d10ef159b0961bc13dcf1c3331a5d9a9ec9f55911c2d11e4b02497be476fcd1e585c070f077b78072b40c359aa12990e058765a0c65cca7240e4dfe514c398427319281cab62d346cb3611989999d4110a03ed508850aec0c3c708523c1dd8546a15df4e94e097722a168452bdb25650a03d774b933cf7a1ac0aa076537e1be9ca585fee125d15ee6e79a77ce0a903adeb052f61281452f5be3eac5e801e7ecaa1a52078a37aee38f9e2d65f27d7ade82e0
                else
                  if c < 4 then
                    0xbee1797954b60ed95b1458098409010c07744f5ce6668f168bb8672181242492cc9d94f8ba39741d334f3283498abe24223138b0b61601b84a109704518e10891d6b7029c15dbaf098887495fd97c174244d70dd7a716c038c114748d75eda245c932fb368a64fa24d8d3837988ce200a0360209257d7d803b8480d1f8bb7ca676992a7c781773ca3df89cf3a9a5e03171bc19833e5611d6aab63db515c5e9c4d75bc738218fa5a87bb8ea61f1728d0b3120eb7c685681796550c4437b640c40c7330e4901c8b8ad4ca68090734a183638c0
                  else
                    if c < 5 then
                      0xa33d74da7528ec14b0f1f370228ee26b17f2c8e0808901d99780118729902f004d3f6a92cdc9827273f644864293685556986bb534b626ec5a76b7eeccb4bc4801d269c5362cd91bd7ae847c71b529e4df70b4d2b7b8851423b662f45891e51b92164d5dbc18b8f27a333ba66d5f014445cac622717ac98ebaa5e1e743f216c7d4c47904dc86ba122398392c9c557491d28198d487e8785dc0c2d5ed6646a6b8c79c9f6937ce773378e144e4d4e48b857595108c56ce966f152b365ab5c6558b289461a1490692ce8c126d6699732eda3a28
                    else
                      0xc1b2ea621a0b94e8c860d5e7028edfaedc0d594c143856065a4f2a0c313a44beb014dc64a17995bb1bd1e20820c94ee94d42ab5b122f63a2a406287ac9f1ef3200d18f1313899e10ba7ccb3b9c493157f93d2e125a9dea7b1dba651a35bf69a92188b2d13acfaddcf9bdc489f03c1f110d6d5d8b6da506d4130e62b5f5bb12cbf34aeea33558fcba2c4d48d25cb99d22eb1a8253656da304e5289a3b2e04b6d73078b9f210dea4aba60ecac2874aad9c740538758631d956535ec6f40f9aa09ac85e51c57568484d7ba873a432e1caa43df3
              else
                if c < 2 then
                  if c < 1 then
                    0x9f421e2f2b4ac533764f9370ab901f0057b6cc81d39f14fc2cd4cca6e584c966b9adea3c233b6a7086a14282d5ef10b9ed2f202de6791c838a12916792530ca9e31eeda0daa969b9d9a9da1fbdde646b2e3647403ceb9a461339edd98f22749eac7cb88723dedc2f2e2e7c838cba4b02346191cb7a235b3851094295c7e8606c5b603df5ced43723a5b0ca3bc960095d3ae41337bc933ec348b9b1c10d4b08782dc600f664deb75e5e95d9ce9081cac5a34793547fb8ee52ad1b0aec4843bc94d4fea8bb644214312432dc08936cdcae52a2
                  else
                    0x5270e969462b35b27cc23b809d3a8b2f01e406fb318b86e3ec9f0b71c186c66d5e8c0cb65dcd1a15d02c342629976c5765b7c7b83d96c02d64644e91e8d798aa30620a78e68b06947ce39ee4c571cfbabbd29b136c017011fa7aadf4fb9190faa63f332f139e7530c964b8c78a906d1c7cca29e0778dc366a6ee011d6d6d0241ebbf306f21df27d503462c6c0662210fcce553ecf2742335b014abf5b1981a7554b5af6b1a005bb2039ecba2e846c90451d957a05c92550113ef9949184f0a6e662531bb61ce3a19162e3f320a6c22cec116
                else
                  if c < 3 then
                    0x17535319fb941b3396f134242339ee208e159b7984b9f77c4d536b865cc83ad670e4f5381ba094408ba8a2771db278030945f8b38634cf21eba55ef92c87ee15a0db8f265a4268a256a6e81341bb9393702f64a504eef2e2a4ae5d45ece00bef4e860c8f2e03c9841d1423c44b20b0861062313c55de3f36a1f5448fc7265d59c5d0bde985a5eccfc8073161a5d24006e9de5273228804579e3de762d39d9db2356bb743ba8f83430981b07f21194e54907d0e9058bbd51722b1db20e6e66a958636366c6bdf492e511b03901c7768aa1713
                  else
                    if c < 4 then
                      0x6764d1ea4495a1351f408cacce618a44a919196800c71212859c25678b14530e731b5e008712cda6add42349157e107c05a051a39690204c224e64ac1e209d16c89aa8d73721b6a5b98e68204d6a33159d0c21fb702159d98d1e32ca6ac8243016c8286f37cf6188d6be3b3be1dc63b2498832b63cf05148426d28bdb8abb9d8b82cbc0b99c568cf14b7d0fad49946338df2b90914f42ea31850d877a4e49c90da82ecda7509ed6423549343544c33bc34c699cb376815891d2cdd9903ba3c9eac4c2130ca2a3f62d75475fc933c03beb0f0
                    else
                      0x4cac02f1150bb1434fb4963b566e5872a179e5b9ca321eeb77870cc8f3c68d5e002a5b40a327e31b8e4c984cfc72ca32ad380f8003d74dc30c21df101c5d91eb4d8f2b5981e11d05cd2d182fbd43c539922ed8f469f4592d4115283e607e81846d2d469c7b9995ef276461337a25fa60a816cad6343eabb81e43239b901d06182011d44cb66a17575ef5d958e4a78e3619e32db933b4513c942d3483f1b7af791609b4e0aebae4fb02c8028fcbd2ab3e0739369b76a6acc999749d12499865491ec45fdac7152cbc1181b90033633c84e8b4
          else
            if b < 5 then
              if b < 4 then
                if c < 2 then
                  if c < 1 then
                    0x99ad8a44ba9694b7b29c9709a651c595b8cb5ea7507252ba9a542ae246d94e69408663af3f77f661531df10f308d7902ee2dcee53a987a25a0260b5b603ab72705db57ac333dd7edf07b01d1a9b49db7e73037a36eb70386c314f3a12694fa6649bb2725c38d033302b94e12d8295971b89e4efc04c0f06ad35bd1c87027a3acb4e113527aec5205742e5a4e19a29521b4a516c5d1334dc608b90e031d0677bbace5359e596ab77b574b7090112d78096544452754763bb4aa0b8589d58715394887270429ee9ef3ebbeaf0b1f22acc90325
                  else
                    0x7621fa2d1e727d0eb9673805be08f5b8d1b0d29e253a0aea07bba6ca36069b18c2b6ecc71de6479c92a4c4cd703789d62870e8b6a2f78a7739d532e96a4e3c3fab6b5f88f352e6c75074caa76a874199c13478f2a50cf69510a3ab218f869cf6e9f2b2ad4a07a78af647607062b56dd1714bcc7cb6268e6f296a5487cef5cfc702de290957709d8684c06d870c7240c6d0fa6bdd58c4b0db95b99a391a915c5b896f3eb6cd3de44d355e800a8518a03a366fb9c848375e6307acbeae9b309ee28ba58a5610e9917630891accaf6cfb459699
                else
                  if c < 3 then
                    0x28ad13e48283d191b340414ca4148237080d8a1ca800c767594a92ae12dc82c701427eaff119433abdc41a3b20ee2e9c6efa799a53a13a67182afdc101053ad5234391ad1b038326ae9d7602f030b5770612425f04d768edc6e0115e4dad0333e818e01e2e89011a1081fb5a682ee9e0c6f09fcccc7488b06683dd2378dbf373d021b84c7d0285c1221774ad69ac3064dddaaccade8c0416074951bb3ba9751033eb53a2fb6ce635bc1d2136b9b3ae1cc074537b1d0d1ccc0382ba42a845c95f4a7ad383b917e4e0e82add3aa837b275379b
                  else
                    0x6380d7d64126be93d991dba51274a1279b3a18eb2806486a8fa42fac595fa991689de92ce458e9897af3baeda2c01ad104b92f4facc28f1d627504f2aa2e78e5f6234d8c1794f3134a03d6eb60f7cd575101d93a9ecede5cb30b9dce348a5e26ba53b8b408f98883dbaa77ce447bd0066236ba31636041c272166c6a9e76a1ad1dc78ae87bc3e74615da6e7523610599e344a8b6aa397d1454ec1968530694b0727444e9f5316be8d948d94750a4ddff2bc54f0b08932c2fcf33a87e26552d45d09be56827026d10c4a9e1f33135379cacea
              else
                if c < 1 then
                  0x699a13c88ba605eb09cc9f0e5e80b856115db9997120119845d8e40ab72f3bb6ab5065bbd3901f4178255b5793486c228e42ecd87db611405036255a0fbbae2e24efd01b178f44caaf5be9e211eda339328ddaa1c66bb6877ac56b9b8c78ca8bc454a642dcb11682c974e129b3a0178ab272e3366ed69eec3333510b2663cb6e079dca5cdab2e48a76f053c916799e633d3a15d828970306404cc12be7a885a489c8bb8d4ece22101031aa823d24b7283a1e92c5ab8c6f4503cd8f3c74d38bddaec7f750ba6885f30e106a80627aa21ca7f1
                else
                  if c < 2 then
                    0x68414fd096d00d8a6ab72030b136b5f09da3515a7a5aabae6e4853bf3bd1c2a5df9ddae0ba34dcdad4855665004f305441dc00b295eef005b4c3a23483ab7b6e75525e274eb15a6606ea9bd913e0d5eccedbc1175e8b66d9c7428ad9c49d29d6c40e63c7800ea1f315b3b0f4f04e80ad9105832ecf6e855cba994a5db97c8cc6f03c6bdfaba42d1d7855300de10c1eeef3b697b0ec4a0f6c0f247f0d8385f048b1b7e43e7285d4704f8573d28bb93c2d16b4cb323968e7d2fdcba2eaaa6db9aa2c3773a7997932cd061c7dd5925172b750e7
                  else
                    0x6d018e4ae40a1302fcaab4146e6dccd0ba6cadac392f27375ea5a0883eb879479fa32869afc56f5259d13c4cac2bba8358a9d975b4d626e53af37819bd4324884c53cb6dfba298ac3585562587b2c28aaab9c4acb0b56f3039f4610c6bab724d8fbb6ed30aa0dd529b77abb87ee3ac12d4083420ba671cea328d742b916332f64084421fcf0ddf09ace4d16e2526437613668259c0b1da5d9db1c60642a0f045536a24db1807587c70c81d047c296b1d954a72a80d5bcd56fe18b08cf90eea46938d4986763ca63b315e4e1ea4a384547511
            else
              if b < 6 then
                if c < 1 then
                  0x6c91b2a0ef2c02c0f7dac2311ee7df5c3c6508f4f590a5b49f635da8c9ab1fc1997000c64f339f16005220eb680d18e5c43aac4a83aa39d86c5b5d139ea3a066d4f8e7aed98d92a54040d1a859d070ddabd48645665f12ba3eeeead794e20e1549d7888274475e1dadac908c1b5626f0c6bac2a0c5e04d585d00562e1773426c448c514940f6e67c7b4f31101180a314c006e1ccf6639b69200dcd61c2d46a2e722abd457b82b0e40b511c30743c124d2d36935cadf6f204cc579d6c060526149dc8fb7afec8498479a12be6847068d75cb1
                else
                  0xb51360e0f627028a321a927b53349fd4c08fec05074ccd5a9ee33158c41f16d50a14b01f4ee13629edc30a85adb501ee5c1dcd1b0e99346b00f09c41670bd8bae76eb9b7f92f0357d96679d5da1e9f450b99f30c3b2ac8786b886215d914004b9b88f55a8941030117772e6c793211d96ef25a5687afa289b2c3e4ec5695120256e00e91b29a9e0b884449495691e59528e3e58c0286d38584eb3de9e54ed763b98328fec0293ee32cf774d96a349419d7d3a763114d9eeb654ebdf21c41f3b79b64905ec8a43403ed206d5018138f9e3794
              else
                0xed04f9cdd44bb637d521d9447b22c8a4c19495b5f4b2d5df2d0bc9376c0f15627081da6b1f10059dfdd48e95ca802b8dca2bc5979e340eac21d9c639bd940f1af7f847cdda0026d84b83338cb615922d1e929dd40eba11426bc38e3393788638c7ad0b864c66631c91dbc5ba69491cc5d6599130a30c711ceb08d681e4c67e49d30019351e6de5daa88aae45e6714746b534623c53ebc8f2c009c740208ea98c0c07acf4870e8d0f6dd82db889b08452837ee6088a75a284f12804e9377444719c8b42c8bf0ee021593799d12d46a6c4b500
  else
    if a < 20 then
      if a < 18 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0xf0a5d3adc9073552fab914e033b7d71f9f35a2dcc744e09497cb1455be69874eccbebac0040ae3d27e031834a85cd78dd62e348daa13a6de7736b515009ccf1402488a9acb77bec9a490663660ec65cc9323a081e8e0af727ad3132114c007c6729105ece8cce365b49152646171fca8663b98e92cd89c42df1ef5f29f0560b817269ae47259ca9474b12dd9face4d4a2a30b650476e17bc51ee2234367a9ec9fc12c4a25881b62139157c98ae54a05bc83aaa0f334224ce8d55bc43240aa88daee797a22033b3c3a0bb1bddaee0643bbc29
              else
                if c < 2 then
                  0x10b6a39ee5b5e6365fa3435246e647d2db1a6df9af705b638c687c1f088d6a1a280de3da2d4226c23d9315389c4e06c601dc20c66ac7a9661571ae579e44df8f66ec1705f22e07838cb17a4976a5ea69150797a9d3186ab45746ee9acfebca00bd6a05968d885d8d25e5918a74ddc1d35a52ccc85dd1a6036df8fb443ddd4e46e0d66324769c7692418c00fe38c09b0a14c8e65e98d085aaf20ad8dcd4578e850689771442ed8c2b00dc6aec0546d8dca29ea07c60c785303177052cce05db5d25eea2257c341f8b73798f35072d7ca31e1e
                else
                  0xd66c606e6764b15432a1c40ba54665c9f40aa240d31044497c260ea53a21512c258192aa2f70513a24d866edcd4e846a8b375ea35ca7c9e3d556120c14f517e79c792ab55283c6c771a617e366740270c38315852ca8f3b2b2e2e555d1c8045c64c110d08655d975f1eb81e36656357acda2baf7148ac44426d6a7ab21a274f36603718d8c2a9c2e3a9748511b40d0d44618b47a6cb86af467bd040c0ed39523cd6c1cdaa574d7d7e1f6d79770ee7ad2d00591002f4d9e144d3b8c24f785345bb58d734055e2bae846d3696548574707b6e4
            else
              if c < 4 then
                0x4ec2308652da8c2399cedb302b347556c2841c119ca1d9c6da043ced1e45f294a02e33f90ea34e3656b22f0e88591c32a2e710a2ed62127a4fe4155c74e6ee7665776eb9260c4486c3a365487e7cdd2cb55186831dae7aeabca5b9103a7a40d764f3af26a2a4f1b11b5f202e3a4d9ba20d04115024ae9a2d5889656b40922e49b4dc0e1a87575ca8c832092b900cf941665c07e809d7c9fd1898c850841ccba8e3a09c286322d776d1056cc0a718ae97dc1eeb6af0cdac2b43b91b51534d7eb43f5543c753c84fa59715eb30ad516ce5c2eb
              else
                if c < 5 then
                  0xd112e08e804abc399c895913ddd7a50ef67aa81ccd7400b27677f6026e1159a0e192119bb500589afceccc2b72d6f8fcaef423596ae0be724bad9784753d051aa589aa11ae8bc50aa818767a1c9c681427697ec9b4f222ba2e952903a63e535878d1cec92622f30a5d11af27d6e476d77ab7acb2396987b6d1542a87c4dd0068c89e56380b2a3bc02c28df8d9e06cce95ea856860bea5f40b62f66df0f15bcde8911c10ef5af499eadd7e3040617bd786116c75828192ce014a09a2375c754650f85301228b01d030171242199f8c49d6caa
                else
                  0xa805eb86570d0016cbab48cbd55a7c5e4a1f7c2aac0c206e972b580193dd0220aa995d28cec9767e34cfbb4c855686483ced040de733de8367ac5774b5321caa23ef7b8253dc8603653af46eaec5e189c14ec696b1a1f3d46c0c9e0b16830c95b4a044e761a371ada190870c747619c76994ad981d3995b7331caccf0704c1495a4e0a629f01de49f7b9cda63bcf3e3c0fae8f7f058c9800c9bd4474d9f846e1bb87b45dd6cde4076ac5f1e495b71150a2a814886c12dfb19a5fb33dae151ce85b5cb2cb690d9caee64476b59188a5b666fb
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0x684320579ef22f75d03ac499bc5d5a02a7f79a850a942897e120298a11692975335784d8af7918965288cf0dfc9cfa993eb9ef50db2eed8eeb1d512e7ace2dcf341f576cc82670c95957278a88a73d9750bbaa8d5bbc57b50910624bf44addb28ec065aa2be300a29580a3e29ec3137ed00e227abbd5b2bbd78dba642391c5ed9eb0d8696229a1d300efba69532e9499cc59c506a15239d2a57ae240b9fc36f317d7be97cb0980ce1f101307b278c3c206af40c0845224b45b349919a08baee426d6c34eaca40f28954963d7e889149c9dca
                else
                  0x46db8518adb5d332df048c6caa0b240f87a9c782eaa1c186ef53c4b79a72ca4c6dc82d6e48e879884f2e3936d726e55d4e4f1acdf51192b6440a5b0ab6955c3d444cb9b5b9d5319f1cfe99cf2b3959720aa2e0926b9cdc10848442b9e4332e51797086ca54455854957c00a898bc5c0b6b464ef9cd7c9ee2756746a059de4ba6cd9439dbf37f168f2a93cd329c722341ec099d64d981c0441742ce123195a0ebcdc63d75171a4626810ace98c20d59c95e827d4a7e25183ee54c08d1429a1d56a45e472eaa5014a74d20c114344dc5398df6
              else
                if c < 3 then
                  0x102caa95db12059a5961ee98ae6e23ebad11a5e84927ace85b2c2aa35b7a5977b4c655d77280ecde6f21caf49f4586f206484ba487dc7b66a14cea10dcf5cde776f4371063aec9ab0ed703be1965c734ac8689eee38d99b4688eec62efa6b3c551231c1174f9eae8b1cd6b9ab8e94c42b70df3418b2ecad58dbb6aa274195fca3131482e0a83e1101e6c126d98a7601f37bbb088142c3921763266c035c302cfa086dc93063db46761244fb39b44ed46f0dbc372151c488d29615a5ed0e25643eef6b8e447e41787f2e305535f66f05cec21
                else
                  if c < 4 then
                    0x7689271ea83bd80de91d1c39d99b95d139a0dd99a0ddcc1654e4af1553ee0ad1eede8e2eab62900d82348c53150352a919cc80a278298541fa3c078e42d80ea131705663f17895a959e656acd0fb2d0c20061e88a4f03c48e12ac0f87cc908b91a7697f0e19680b643473a960ca79810e3ab4e45da440d6286c51b80c8491b15880de9fbd88eeddc298a834041d79cbbb60ef4539540d8134c4b325ddb2d25319905d61232c8dd09c2c2c99cc8b478c6bb1072c536ac47af7daa233edabc774e2d9b8fc4233989dbeddd30f76f52ca93bdb1
                  else
                    0x2f09e92d17d91ac1cc8198e509aaaa40f7b00738766e915c26105b6f6c46b580c0f213afad68fc7b20878975a7803305e07af55a18d4b42f27c5c5afa246206942b581978e95717b02aa956f9edcda5bc548f581c169221a400346ab47ac83e190b029b5dc8dd8e80d7caacd95ce40d5c36927b5829a1cad9f5df7089457ef11c3200ed5a31d41351b81ef54fabb36e148e870dda544edb9397a69a49fa30fb97bf15075f34a891ac1eb674b54e9c0f46e38aaaf61eb15a89b258c061c610b03918050ecc21810aa2e5513184079a9c04e70
            else
              if c < 2 then
                if c < 1 then
                  0x5486f7c409cc9d9e57845998bdbc77dac69440a2b777482334a421b1ef2e1720a965c97b13c174e361d2542bd90f5dba7d545a663892e6b12347954e4eb32b7a6d7bcf59eb6a30d0df03217cf0509eb2fc2d92a71af0953ad4d86df9117350449e9c3a6aea8014dc4d3c4d0ddd1411c782348d5429441886b7a0f35e8124b4cd51b3ba690a1eb058d4e84c38d8aba2af66ae2a326cbc937eaee457c2261071527410b049b819f67a88cdf981912db78eaa08290437659ce33d2d66aa1a458d30736204ac87222f43418d56bbb6ca919a5244
                else
                  0xef66473a9d82e775d8ecbecaecfbe1c267c6a94bce4d7d3b7db17865b092398a337dd4b692b8d73950039887ec24db71ea6b1b68384c43b5379f9094308ef51e4e9f86d2c4572c752dbdf52758f1624789a6a248d275b638372f122019dd2caf5eadebc7459b761dc70a75dc79830698da9d3d223b3db77258819db537ad8ec9e81e52b899a5807307413d24f491d1565f369b040bcdc14e99d6448ae2e7418ed5293d100e18139006a76b2ceeb348938d5c7d5c7922217e8add1d8dd7a479232c43f00af02e7eee58e12ef184905095c3fa
              else
                if c < 3 then
                  0xa6ade89a7d8234f72fb5a20e6ab471cdf7af218dda10e19db51a080ab328f062dabbc64e6049a89633e1213b733607ec81182faeec1150234064e8ce460c2d5c88a98951ed3319e72ea1894059c765d37c273f1c925e45754a2d479a34ba79fb8b1215341993e85cc71df25ebe1c026a18bbe2b4cc44fbc74aa7c5d31d648e12e232fd5c5a00017eeb88eb5bfc216f1be8dc2b73a62de844ac3834e53521f101c6f5c086d2c054901c64edbf750c34f8c23941a0a3ac96b771f10324614c30c2adcceae7a747e371e41b96281cc9ed04df07
                else
                  0x5c035e45c2f24251b39c0beca9e5689fb9df1d987b84782f40617c7d244c657aa156780146b4c7e40d1300a8d28a1865c09ef1f21a579f06a504494052faa2152f3829c935c5368c46a59c7160319a49c5d02202ccf215c53d6f9562f6864c4871d442152c11d4a1a8b18dd4c76153ad37102c18a914713817229a7d53384122d659c118239c2576361cac8cf639628c44b810a17dc48f65930dca8c785443aafb30c7c208ce5d9f99e28b0aa24f5bc03abc40f651d569bc27b29d25eb3b1507996b90d999c5bb71ccbfb19dd733cfd0ce1a
        else
          if b < 4 then
            if c < 1 then
              0x7b8c50472ca8de782c75e16c85ccfde9bbcc86311b4351bcf24f0d1ae5978ab3a6d2ab0a0b83824ae7b30311893b348373ac7846ee645315dd531532900a65938ba872b1e35860337ae49ba1a3955f8b310910cc6e44aea32c7a70954e4d5cc76db6a17608970a13bc2b1100f1d5744ed0a1b3d95828175d198b93323178203942d0c75e5cdca479ba22515e64085b08f2e331396d15d8d113d08da430526684a96db682f9f4a5d51be4ae8758f19485e5288b172b31fc56ac6ef1e9fe91f31b4d72ee0168413bbeabd478f7995aae2cdc8
            else
              if c < 2 then
                0x186a180cb07579a425d9a7a76f79f32d07db54109326c481b62d8a5a005a11facb719cba4f492786ab256640dfa9beb9b745115343dbb7bbd3ecdb0c32d5c7e831a00422823aa46c5154106828dfd9d3421c2bb94d8c379619fab24914e390df111c9c3621600043c90273547dce0048d8f3aa94941a0d07b9cde5df73ea84d5fa782a519f9bf6ac5117035eb88594f24399ace5e07bd53f21b7c70fbdbc5c61375e48826b30ac4a61fecda00aab6026d6465a9d00b7dfdf862b8a88f04cf8af787d5ed427674afe1b128d68b7a689561032
              else
                0x7a941e5e6576617b019171c0bb9599d9e69f264bf07ccc988cdcd2e0581e1019741b5626ecf1ec8fb5237b0df38ab9384fbdabd561875ecc6c9af6800fab320da997bd9e6ff2338c91e98ddcb6e8f3463a8e1a352bb9dfb1bc257c599c04b1599b554022a92aa51db668b8042a9287ad8a0051a7599394012d01827c21f4122d0f8cb86e8c905fac848fb354a8511a1edeed4e6156f34f29e36c1118d1b853251cd4b02c74547c3b7ec1d8de86aa11dab912a276a811321af7d8262184f1f6983ddb39b6a46c7cd23b991eda7889294aa806
          else
            if b < 5 then
              if c < 1 then
                0x52475c7b483aa0d7b36cb004bb20d43b66d7c579c3161e9a622541d18cdcdba9028a7159abc67a5601bc55da74608dd47da3ec3c1f02dceeece4b387cae31496f1ed348cc56a2833990d8d282b41f1a261d08a31078f0d982df8659eb2a672fc23a3da19086f455510e49b1e8ad29159b69f3088667ba11e45f5419786c140d481e346130109018347881fcab095423c197b0e0b02485add75d0518d55ff217886b44689bb4520f58e45a8ab9bc42f804fb4ce02475e3c023553512f35b30a68d5e003a81775e692b6a91411b0f2ac1e3ae8
              else
                0xe5120e0fe5e41aa45e93b359cc0120e9acd81f6a4e6ab506d7c20391bcba7762190d4a6817343c2367ae2bc7815b04c14c536ea46ea9cb2952bcd51c1a946bd961f9c27a92ad4675437e5a51be8e0d275424afa72c7898d40798177901263e7adc9943dbd5815846389a7f12146609fc3e775150a28650b3888bb1b204f76ba167c44aa63adf33c43a75caca610c815838432cafe94a466920e1444e27775a25eb38af6c6547ed0a22980a162bbd0b76202505dcc53c4d594eb9b598b2dc3ad4572c1eeef0bbe35f22f628b359c625f4acb
            else
              0x12d429319b89e0bb3377706c48db6fb74de9915b906d415f39ce156e4df279f966d791f5c769dc2776d977be15676dc048c9b621fd2f893cf02805b22697d59b91a9eda831445d351c533935b087aa7e0e837631c164482473446abb61b42dc9c795482d2a5495b9711a8db32b49fb945663b5c20978d0107a32ae6ee0df16188dcf3873cb4da835b177eed0863e031d21c58d94052d37b73159c16a1f1a82dabedf787e68d1f8b3dc5e9625312d46accca8a2b261560ae54f120ecb8c218ba6c25ac74915f4aba984dcc146b9f213c4fc71
      else
        if a < 19 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x175721b207ca7554d125dcb7a826eb681413477593b5c137ef752370dada8a4876922d1d32bb4a4f702dec3ef30f2c73cb018b20a96cdb318b5741500a1972c3339105cb47544f13e79c59d5778a7d952adf1006daf12676f7a3790244b64e54da04c71d248c60819861369e8c2e4960a5aa474f32b441f446e8b06474b2a5dc3910b38cd6c9d67939ae8b58849525e22cd801ac2d532021ceb565c211e3864578a57a27399acbd669f036184af6e9ab566ba51bc1f8ef1537f833cbe8d8051a8297c95ac915d173933698de5c67fa2ac8a9
                else
                  0x25213b8beaa1e13173975b8594b5b3270d056e5d7af0d400dd5d5506d57e5487722e72c2809a2421acef1f916c654260e072dc5844995a5fb3d0c1a0018675ddc05bf638a761a9044c376a83d09ae5b0dbd9eb88d4918a9acc5d6383aa26a7a9f4994f11754976aab6d22f835aaf83814591e1db3b1fb4e5dd8666426dfccba2015e4644c06dea6630f78169f7cbbc49587db3d2b96d2ac8e4abc471f34864f0e81455e46d78eb58e9b38736e1a97029beb24f2385bcf872af22fa406ed1a5db1371fb90cb1b6a6d5ac99b7194e6dc079e5
              else
                if c < 3 then
                  0xc79308014538e68a713c9b8f3ac3742cca910a585b0840e9d12151add03b06c9dcd94bb22e51af21c977f3ce3346426342aa28238a0392ddcb1f92a278f03218d7b244ed511fbe865dcb00819d03b9ebed4d0e717c12ee8ce7e67501dd14a969501de8a169912abe4b33500dd6d9197194c8a5c1f4edb9dd2b16f967b5513d450ebe41cf41c376641bb036365d4e3ba06aa9f06f1bc2647ec11604c4b6c3150add0ccab86f78b81b41b94b30a165d99cfa81c5d31e41376c667672e625154a947214a4055867308ac2c4124de0284b87c6a1
                else
                  if c < 4 then
                    0x4c40a3d80612f21aabac1433a40eb67e635117496d929b85930d8f9e65a471ac582e1bb82cac69443df0033a6f36339aeda4bcb53bba0e513469f4a24b279b2795e91b1a2fbf8e1ed6bcc29168f71d0c83c96edea0bc411d47639453ac6a4871b9f66f2bc8257df231e46f15117ab6a50b23a097b11f1aa9afbbd50b94126214cfedac3a45af1d239a681d68143cedce45516b5f29e47f368675462236450a92c79b01b52ad53eb6d700e68e16358310de90f56564a3e4c9dd5214922b1294d1f2be30d300678450ad69273ca08333db570a
                  else
                    0xaf6c0571aa955dee375afa0cc5e1864329a48e5b5e2d7590c8eee063bd2ee76deff1749fd70d6a590e797371319522f1603603c4d84a7ef4727a6e4f6439a3818593e62a1ca1d10d065981cc5e9c91e62842d1107ef0f04046cad5cc1015b6a8d7b5880cd3899487634117d7ef012878a5e432b22d8f59041f72c1c0f658e0a2a43020c96d578331986adc330b2399162e364449b81506414d3879a300fcdda973c07eb67800d7448176f8cc763cc97d3893474db25be12a10e1b460795e591b25994408dac6e5fe588462404c35fb853a41
            else
              if c < 2 then
                if c < 1 then
                  0x5b5a2906f2729cb00309929732b14f5f4a8ba875f7d61d653cf92d75b23391aee082892f05f65c4e992decc2cc873dba60ce8a916c65afc6f3011caf3cf64a60eb35d85341b33becbc3541e6d8839405e71a27a35b0e8b960c2cc25ba58a7532aa3303485c0d35ec238ecf06da9aac449159bb4c2a31cae44fad2f194a682239ba22bcf80842475d58ecf3b4e23e08f8de88a76e97df03cee3c97eb6bce63be9e1948751a785798c4b6e72ad9378006c6f792e88b355c41698567f5d110705e691052107c82b18647431b87a7dd7353e6290
                else
                  0xe63a3b5b75c0b67e38763145c17ca8d5b1155e9c1d9334749a71a0b06d1220a82568372cc317ed1ad2668f5b7572111ca691f8b2d5b816909b48ccef69ab8f16ad125efa072dbf14d839fa8a06e24328a5a4e84dbed4057e30ef3557f898212507a5ddb2f18d38c2b433887562e44ed57b918fccb1ca7cf9e25755755ea63e15e76f0811c0c3bca8a14d18632f002ce1eeb133cc09c88f71e56a81418506dd42d5308cee34bbb5aa2326ed30ea1e9b9a4e5ea0821d85ee449e317906078af30cef9b69b8c7d5796ef307b508df9123306c64
              else
                if c < 3 then
                  0x7f0da3404420b8490d58b1dd23b693134d053a35df5780de7aa202d09660c65587f21a1d452f2e9c302ea648e12a4afc7ccea936204e107a1410c0f09900b6c78b1964bc5744a09cd43e33715ad8857b8fd8c01ac8eca41c6337cb1156cfba87829bf3390eb1794237904db49214034123956112781b39423f2b5b8236511cd055553c0b3adf2b7b1af6011e56867e2866c2776a264c8dd1940fa646c8dbd2e0fb8b9f60bcd28536f2f59cbe1710dfa7114cd8ee71714f2492c295680041e647b626f051069cbdf5b90a020e7cce83835568
                else
                  0x2430112d66614d17ded5593076f0eba4116b4f79ba66212fb153f5e44a7421400bb0b09c7d58925935b2c42db71ed23a5612058b3e0e9771f06aa9820d81e02973b7be500f6c571b005f2a3267dbdf39659f7490db84b460484352b2de126bde5ab0894f22c966fa67ccc716b1ab4e50d1927437883a6e207d24c40918c1a338d7d83cf5d9b17c180eb93a5b03c5328f634826eabd2f1ef56558c2f4eb849a0424b5af32dd97972dd5906f50cef2c4da652b2dab9e14f1d58ac7eb52e06897935d774c6485234e66b8e263c1c5c751cbc5ae
          else
            if b < 3 then
              if c < 1 then
                0x7721ec5dc1dc5281434ab3478e57dee2dc6505bf2d2a1e6e9ebda4441a8d169072c4311d1e79786aa5e0dd5907aea93944b276e060e8358728d1adf38ec89b71546d20c692eba9b3e51e7c7f7234743a3c1864258fad938ecdac4895f0e2805ac2856c36081a9730c0e17d888b5cd2c12102e477df34604bb46bad2d27650845420dda24448854e866411896277038c22c2024b279cf37ca51174bc7aaa4bacfa9037e78b40b7e1d7e3e51e56eaf1505a472562218c29b8c8caa5c1ceb8f6ddbbd4c2cc145d2a9a231c4c5eb29898f498787
              else
                if c < 2 then
                  0xb350c7e346087701c3516a2479bdf70af19eb2225d1b8f4d595108f89803393f0670114cba164d43b88f1703b9582932ad6380516d7959297c6095f3f5219b294c9c409514de84f76fc492a44388fa4aed441b0a0bb8daa8b41a478d099c62e76e7c5d12956c4c0c06879c9007c11d3a206cb7b00e166387c22637b13c16c0a996dfa768b9e6ef3699d1782188a43ac4e1b73505504a66b82edc9eece990babbb2a449b886e87e614bd445df6dabe10b87201154aba54ace0f9a592438f4dc5a571e7aa049dbb9355549975e9b278367c76
                else
                  0xc11e62a327c6d5da214650bc3c5b45320ceeb590f1af79f665acc543a3bb26ed915ca19604cc0bd54a6a95e5ed61dee0ef664c6707993edaa5e5540c6e7e6565fbf9b85f3bb47d6e8fa4f84c169b1159ed3f2cd24e437a93c536c463575683c1dbba74ea4bea7e77324b317b50ec9d7ecb61391ab20f9ca88107c0d25d573a16dcea4515dc6d57267937deb9747114f36aed8d52c00dc77a5a2769d23d00d27da09f65668e082f0001dd5d03c86bd90987b2053692f999ce338e45ed692b83a90a63f1d59e720623fcf0cbf93b14b2667739
            else
              if b < 4 then
                if c < 1 then
                  0xc264fceb72485098c03cdd03bd5c87e25d8cc8588aed948491179912685f05a0379ef6f1e49818765264a57819ce822f521ad8190d04a5e634e63a823e6b973b15a5d0416c048970ce29f1c5e749008042122e8a11687009829902266dec49f27c1d3c24baef2d7e23650bc45666a83720dcaceda59ce2a8075381c2720051c0d072967c56bbf8eac3298e38c96143cf16233819daab7ad0980141aa670940a90c00d17c1acbc986c076a3b50d0c67cea4cf32cca33ee53cce95982270898a8650ded302527a7661c8eb9566978b520858dc
                else
                  0x6b16df663e14a355b5de6796468cb21abc505368c4a2542609a314da311a6a22ae0f480458c9d5345df2076d553c50f3a955a53e30f21ec7c2b6498c040029936c7674d5f20e76493778ba5ee1456aee9899a5b84d9299887db4b1772677a7b56d67c4a5c30463b404ce146c44792ab8bc583b7bcb93587052f62fe046548b13c08f9d74ebaeb21f8deba565bba041e6dd0a1a1cdc93ace05e536c2cab8649a1423b7f83fca74597d36670a6760d25a088f31ca9eda7223f84bc34f25ac76756d8342acde8983975e847121bec1f24379cd5
              else
                0x7dc561847cd76e98348e37d8eea70ba89b1e7a59634362244f676b434d2ad5509d4f0b617c13fbb2b86c358a8f16173952811c04850571c0e0aba459cb1bb02b1a553f48043b61d09c3e28a3a7028615f835f079b7172b7d1ae719d0ada319caecb1d2c0d285ce6c30f0d59dd627cf931ccf779429bf4383f31d7301da2ee6a90feac6ac14c203dddbd569398b50692f938ece47679359926db02dc169bbcc51019e89950b7105726acd77567004c6831abaca71de0a0107738f9102d1227787b35e2a28faf9b9a3de609361951a38829eb9
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x30adc46425766f2d686270c599666590107a76698699e6150d09ab5571c925c475daa182ac202f94858f1d48e91b6746d545ee420ab29774000ee8d873410d8ec8e3463b47f07218ee8f33450b8d488cc76c05298f1d258ce04b6db2f025904c1a90bc2a591ba6f3c3bae20911c881b87a269ac5800391c175b9211fa005a4e3c6c49637c5547b09769b5d95269f77f190783746fe1f76ef22c0aef1b023296c2e03056d89b5f5e28ce8a41ad80a90f593b4bb3a54c096000d5531da48c2c3e743cd40681e20e8d7800b3842c7a4800a9f2d
                else
                  0xe223229113cf5d141e15ee705fc054f023ac819b47a31cdba7a172f0f0a445f8dc3b05ef4e1a3282a85f21e0018b84628f4070f00e849ae1c74a6aeed0a2edb1d7d5efc8f1b400ef5da40f1c4cfae06acc39e80c5f09897a7807165e612d81760938499673c551f61f7faa03a1ba1d280265726ab3ea31147eecb10e3bd27bc08d0e1d6c22e9651ea0c3560a2c125a8450d924caf64a99f4629355e0a1b370d12b2b8bb6300977f097423358850b3b675f73c5aad832d21adb90a95356b991d4288b38b2e1f67fb23702365f99d6645f14c5
              else
                if c < 3 then
                  0x286c2242c52ee31cde0462d61b8bcbd1a6ec3ac7da14c8983e0805a4f1ac157307ca7529b15d5eb229f35e2b9e2410923468ae5509e5f0c4aabcd92df20bd67b82359aa3445fbc574abba6bb964a19d7aeece997ae13de0a63e857a9a0e51a136c802268b6982563f68406bb8e0eab2049b812d3572470024ef9e27a64616b5d09375b22b53dac2728131613d48bbc9e7e6157ba105236f3198132e6ce49c1c04b5a3080f03a94e51f55ef144d2fb775978a5de8a1b3909a0de666fc516ba52a9160e0f197b3886cd5a80245873c0745a920
                else
                  0x368720c74a3b8c347f289df1af080e053a5200bcc67b556c6f5722f73a82d136e5d21fb364d97d441fcc2c482186adbe668d8c2d54e8eb31062ba8b99a72c1f95908dc3fae503361e7ce03af2554b2c67e92a4288ccbc115a181739eacbc72cbc569833cd9fbc22ce823e30ccfc0fad5e9d366dd9bf4e58bab6c1e8959a9ef3cc028e97bb3636ec0edea57dd7ad6bb00c1900d9cbce38b5342c36d8ccbeea677a46be7cfca75b2068eef199db90ec0eb5b8cad39994b99111920d959306b4ee8e32072686a7678bde431cf9310a93e99516
            else
              if c < 1 then
                0x8506ee86d5619ebc82c766014291b4731e2c69036618eb67cc307683822b437437657372d2de1d4d3536cd9baa7c89ba24733c73cb2e01903960d023b15b314478a148370b90edac98ed5a7b5719a26d309971f1248c4f989c552d7ab5cda041a32e7cdf38f805fb59bf403938cd649ac5da8e0acf73a72dc6ccafb7c6ae4f52b867065a942ae39ca32043180b8a7cfb39e2a9c6f03a3b44575fb4aa234b5fc177643456a161ca6de2135f3b1a215569441c94c3a40a9ee47e62d85dc7d077d56b8b41e9f6b72677e2aa711db15883a4d8d0
              else
                if c < 2 then
                  0x8a28a6128e2a116b4ba9b7b03976c6d5d7fba19eca91442898d2a5bd09acd78eba4e6e1450984b0144c9c23e15555364a4524772c616337905223d93913603e501e24d62c37b49ca61f0dfe45798989775435d56b91ecd5fcd1660fe6d22cee8a4321a47256ce44a8fd2b29e341b0284e867ba3d58257a96dd4d62378354b9d922d49df67059c047c16f5a3143e70c7c23301e38c9689b67519e2483696d0d230e878b15a0f140b56842492632c54f108592bc2e48639330e41d9107920380e0a376b9ee0b0abc88c8d8eaf8c16dfabecf2b
                else
                  0x790b700019f19cb46462d48fa247ab2f4822e695d8d6f993adf405a90d04bb5b797a0c8f3c9185654234243781055583048c371209b6b0783661fea098a988708f29cc6bc1a7a080e50831a3690791241619c425322906bdab8d3322e57e36ebc0c3c80c9060d2bad5e0045e823d9a156a0c6b3795353c347c3af142d3b0b15671104aeb2e5eaab1df2a1d66b51a8c79294ba477029cdac19d8f8912391ae68759992b8da76c4cc679fd22f0a80ab6723194ddfa18bc4a27013781fee496c4cf3fb445d7be97e6f8ba64a2ebe5c595a65a22
          else
            if b < 3 then
              if c < 1 then
                0xd844780d06b4278c5594ce991f50260636f5249c43274584ec14791106b1276be5f1c93bc20b58bd33ade5e1156e559d8114bbce03ab91a77685d6876af1fa6f5cc1e64996a9729260dcc05d2e812532052780c7a2c3e2ab7717db3cc03350c77fcd62222e151db5c51b0170d87ab548b24369c015c9ff35b30c9a2d245a2c593544ba1eba8869a99cc87a9dd0b76038879d7c394f13c556d87f3a10c029a423811c3f93c07781022611982713af249125046e538b106c928aba356df94466125d1b9635291681a8c880124ce1f274c2e23c
              else
                0xd68275e8a18fd608db1e2b8ad665e4920c862ca0a6a27d603685a99ba73bc170ce337937eefa5928f7941ede0d68389dae678369e06881fd8dab945a054aba37b3a1a46bc810355b8baed7f3c1124965218af6dd979c296325acecc9a211382641ef057ebd9d2e75c765498de053c1ec86aab92c85cdfd12b9a89d8e82529e9477142360c8cba75480762f72629533492c20ccb8c8681ca670ea2aee5f461458ac743622e19751f941da197d82282ac79a7794329118c77f08e298462bee5e302e866701ad4c496d13729032843aeac783df
            else
              0x41595e75d665ebca374b10f57b8aed6282977a82d89a1bf6d0253a198e45b1e7f49e8cb348ab466a18aae60e86a572cb7761b09451f0b493eb60e74296f70bd98b79056475307244951d9f7133c0e1a562835772ed302de1f2159e12c38eb92c6b41b456d90c96e81b9ad948c1960554aec7c8c74be59d3394e855490ddc69a6b97942d9f172abdcfe873d37ced95079e5adc87c5e8045c8921f82ed79aa68b1d27a22e6fc937e9508d53b1a0d9c7dc3cbd824b4a9d746f1a3dfc36dc63b136d44568195540d80c558c9eb0dd6c963d4de11
    else
      if a < 21 then
        if b < 1 then
          if c < 1 then
            0x75b0deeece4b55c1e7b1490a7eec538a8f1ba37b5535ce90532dd70f7d0a16e5bb433b7ba85ea4313a0fb74370644d503ec0c6009af5225a75e21e9c470d8cdeb15142b13b3530420997840f7e9f34d83c5790c85cabfc6b01a71f9ef42ab11a12e51d04bb88043b2665a2e6bb2e177a139978f88dc2c4c4f157715f13dacda7fc3abe5b1a2887b60a371e1d4d62fa69067ce5754b0b6c79eda38f279a6764ab915a5715259c75c41a2c68943211787c508d916aecf4424986436a36d32cec758a802a123a177d3b5e1ea628a26a40bc6d63
          else
            if c < 2 then
              0x128dc0c5006555205101e99b5f7e916ad8ea62c6a4534b7507b9dd71b315c12c5251f8e4e08f1e1dd4f44102c1abbca898ccb56b1c4110f78d1efb4ccd8b1c746b5fde72a329b567c1f1044f3ea2014130da158cad899eef4482055f2cd82c823a6c732cfd508508505a7c52d30866cc90c2a3167104e8687b38271270ac0863a2bdb201a551a6eee816069728aa9570e6ac76abcec105419fd14be74181c2c4d4c359934ba4f838ccbf19c9712b462383961915052b099fcf3c58ee6480dd18a6e9ad02520a9d8344d1faeed721e01c73c7
            else
              0x5c9af6c5ae53333a21a5fa486d272f5cbef5d52e43051de08dcc38e882066687604d337a1f7bf0110c83c5d13445f585c19611c00c9bebb9b579983704ba3c6bcdc55dc1d1c04d52cf4e02b8f7eb83853ae802e30e66b5eb3c2215e1b4c59e879c2d13ecbc3c0d1a358b3ec95b3ed43343a8911264d6b1b49265c26f09747b979f597afaef499f9fa531b001754580b8c83b4cd283803ccdaaba4e2393ba35eded0bb565cc0faa6920cda1578e8e99a9973cb9c4c3c3c19fcf27cfbc575e532462321082cdf11dfa70b16091dc33e0696134
        else
          if b < 2 then
            if c < 1 then
              0x84edb793a8c76eeb7a08b0b88388c4e33b3c830726b0971b9aa02042fe5a542b570c99a84748022a810269e8eddac4723411238e156fdf7ad49665ead42018cb09110f24a4d12c1ee2cc29a6418261f228d3a6b7a903c833ab529214cf4646c7f3522b4453d35bbf165588b08e10041412abf02c19be4f20321d0f30990018bf0689ad0b64a05599c2387d2b40a4e64b72771d8c4bf9ac22ead51262122d04a28b51826488594967412ae7a97c3a091b12527b9a9b47222982d11894d5748d124946083340e86611c82ebe85c30d4b14a42b
            else
              0xec3a46e4db52d173ee9fcab37da6595d80c097170dc1a089d0b9219d40ced2bb52b31023c1ab68d5b7a8e4d250253ce350a759411b53d02d1a94d5843c82f8d7b918002b541025dd7089ddd88c295a8c4cdc31082e26c0377b2750d3269eb74e0201e06e8ca47773535e69a6d05d45082b36be398396edcd4b2ea2b01b4edc4bf9733d8a4c243011806a693e8499a1400d2203d7bd755418e070f1200545d818e704b712fc0c72e78b6d69558a1f72e57848313c0878c1b9a132ecfa290ba78980974d307d9c1cfba2f3bb391128bb380839
          else
            0x97b8e00914ae1b553c0204dfaf83858387a22398545b9b1554ec46f1352a478c992c66ad954b7bea48f8de5c706fa3190ae08ab86d56435c2632c1c7c4acab98c838cf633bc9daeb484945ba512d00f68fa7020f481eb1895cd6b2a4439babef192c3c12ab7a8e5f0485f9e512b425388decb3cac57a8bf3a253634617d878f4bac8cb9e5b242569bb30bfa218d424fa5670e594425b027539935413a598e80c7858e1dd80ea8834b614e6f3bed1920a1c667e61caf06e9ebcaebc8f32615edcb8c6fb4201e07e60708ea8a055691bcab46d
      else
        if a < 22 then
          if b < 1 then
            if c < 1 then
              0x10156d98f5f5e32859d01d293823bbd9ec66ef4a42d7a34472871c481776703f0c3ec0f19ccd1aeace72474329a0df2bb1f456a5f76a0c25bc1073ecdee044be9491d3a4c408f775ea84f7a0ab495fc132812c382ac18b1b155f55b12a26cb694e37b69b6a41edc71880225f9b4a8660e3eb134c094df5db51a0b6b1130fbe29b75c89c9d6d86dc067f2558ea7057334addef61063ebe115f027518035d41706fd8ba0e241aa89c8bc05e58b9810c317eb1b741e431b716d954eac8ca556e2a9805883119ca42de866336b6aa95a929a5c04
            else
              0x2ee19745865a8f4a9de826f1e2a10d4898fa0006787c38ea5d5211727ce6d4b829b15720b6856cbe394812ce42460e8d4243112f16de88e3885ac5b9d4a3b6cada8d7175548a9250cde46956ade17240a1448eba7154fcc511686403755a5b4e328bfacd4b162db10a6a79ce5e29164d71682c7acfd1302e8f8635451ea96c50d4d5fafa69c80485c9b4120a036ce42687078e96e784ac72df65eb7c309df6789ae83f8d2e71fecf78de8988056c81759ddab29e1c4968e5e6d6c416a65ee35e440b94024b1713a4c8d85eef62fa744bab9a
          else
            0xf291f3a9046dd4bf71e6369dc24115e08513262d4bab1a5e6892ba35b400258d0d7273b30ecdc62ca32ec16c9db8242b85785301c2b81ce3a80f31c99f50f0de0417cda8a3347b4667d29ed0e54bd16f878fafb8b1cb2a8ed103afb9070c72c448e2e74fa5a15d7ef792ce8dbb0a131f516e509cb16c3e7cb93ceec3d4da49a6becc009366ce3604684a5730cd86d71f35d7c7ddaee5c27c1a4dca6cf22a96a93fca3a35fa23ea508737a249c226a2414c77eac373bf351c7c16878712d54ba69a265ad30ecbd259b498dfa475b82f02683
        else
          0x35764f8864ea75a1d8d54d6d28ccfc2b4490a0911f5dbbea1b50dfe8a1e48b76044962f38a802ac9caedd32963a33ed50952d602c6d4c30da2a646f8d176c7d2ab89eeb6531b2e4edc6aaa4c1dda9841907b211685eaee597f076b0cec20f620d1c8ad601f104371308ce4f124b862c81b9095ce554b65d5a2b725a3683c060ce5bd41adb6655acc39af9a8ed9449efcc3ad95038e744385991aa8b779ee59d657374e63ecd0059ddf136bc8de33c8a9db2e62c4be3d4830cd0f8fc98f939ab00da6b7ef579c9676a28565eb6d9e0454d5ed

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 10752)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 5376)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2688)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1344)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 672)) &&& 0xffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 336)) &&& 0xffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 168)) &&& 0xffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 84)) &&& 0xfff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff000000000000000000000fff
  let x := (x ||| (x <<< 42)) &&& 0x3f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f00000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 61 48 63 4398046511103 280 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 56 :=
  certifiedLie 61 48 63 4398046511103 280 pick data valid

#print axioms TasakaFour.Packed.N056.iso
end TasakaFour.Packed.N056
