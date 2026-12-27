import FourSeparation

/-!
# A five by five polynomial identity

The matrix below is skew away from a single positive entry at (1,1).
Row k kills differences of the five even falling factorials for pairs
i = m-r, j = m-(k+2-r), with x=m-10. All identities in the free
variable x are polynomial identities over the rationals.
-/
namespace TasakaFour.Column.Grid
noncomputable section
open Finset Moments

def c10 (x : ℚ) : ℚ :=
  36976984064*x^18 + 4971558862848*x^17 + 315417478299648*x^16 + 12547318402252800*x^15 +
    350709455545171968*x^14 + 7314361434894237696*x^13 + 117964657971418382336*x^12 + 1504312040159307448320*x^11 +
    15376937398131854364672*x^10 + 126937507247602305675264*x^9 + 848272749381349423401984*x^8 +
    4578078415307520959861760*x^7 + 19806360428821078035120896*x^6 + 67760755519260768004872192*x^5 +
    179288932558671218743348032*x^4 + 354021390312581967243117120*x^3 + 491267749303835198538026400*x^2 +
    427536210617340566484897000*x + 175616645481014527268325000

def c11 (x : ℚ) : ℚ :=
  26424115200*x^11 + 2219625676800*x^10 + 84411010252800*x^9 + 1918519581081600*x^8 + 28958027135385600*x^7 +
    304806409786368000*x^6 + 2283130672265318400*x^5 + 12170614231319846400*x^4 + 45249902504128627200*x^3 +
    111757967110250143200*x^2 + 165028473640663201800*x + 110384090162241761250

def c20 (x : ℚ) : ℚ :=
  -12448694272*x^16 - 1461899493376*x^15 - 80414381178880*x^14 - 2750344084848640*x^13 - 65466476705480704*x^12 -
    1149982979666870272*x^11 - 15421170470627532800*x^10 - 161041505165821521920*x^9 - 1323590713118018379776*x^8 -
    8590536110083897776128*x^7 - 43883777070155167362560*x^6 - 174592582967424178538240*x^5 -
    530354449282575717061248*x^4 - 1189142344914515640964224*x^3 - 1856043648191882042681760*x^2 -
    1801809573588542905279200*x - 819600661241604926145000

def c21 (x : ℚ) : ℚ :=
  1937768448*x^14 + 195538452480*x^13 + 9153566736384*x^12 + 263485818667008*x^11 + 5210485888548864*x^10 +
    74885365914992640*x^9 + 806670585426757632*x^8 + 6616586404426973184*x^7 + 41528278329191420928*x^6 +
    198485391520630126080*x^5 + 711157850062690680384*x^4 + 1852292373081423715008*x^3 +
    3315517358029860735360*x^2 + 3650745313457714946600*x + 1865755307308788472500

def c30 (x : ℚ) : ℚ :=
  1503657984*x^14 + 153259868160*x^13 + 7246430994432*x^12 + 210675457327104*x^11 + 4207658498383872*x^10 +
    61072424317255680*x^9 + 664368228819764736*x^8 + 5502854416243387392*x^7 + 34875076920011752704*x^6 +
    168303056404585455360*x^5 + 608830170253632604032*x^4 + 1600960777885858675104*x^3 +
    2892929334085922970240*x^2 + 3215571148829991161700*x + 1658809895814599220000

def c31 (x : ℚ) : ℚ :=
  -283115520*x^12 - 24442306560*x^11 - 966043238400*x^10 - 23115010867200*x^9 - 372953917071360*x^8 -
    4275097230458880*x^7 - 35701642334707200*x^6 - 218873555523705600*x^5 - 977716842731809920*x^4 -
    3103766667558567360*x^3 - 6646875747422560200*x^2 - 8622635899154854500*x -
    5124483494020996875

def c32 (x : ℚ) : ℚ :=
  16515072*x^10 + 1189085184*x^9 + 38452248576*x^8 + 735547244544*x^7 + 9218371986432*x^6 + 79102311192576*x^5 +
    470730684239424*x^4 + 1918546065608256*x^3 + 5125964657826096*x^2 + 8108283145263840*x +
    5766940329207750

def c40 (x : ℚ) : ℚ :=
  -65011712*x^12 - 5725224960*x^11 - 230886080512*x^10 - 5638571753472*x^9 - 92880028213248*x^8 -
    1087226029596672*x^7 - 9274285632122368*x^6 - 58091712434450688*x^5 - 265199441636854400*x^4 -
    860594535151259328*x^3 - 1884480156862397280*x^2 - 2500333653848612400*x -
    1520261341660215000

def c41 (x : ℚ) : ℚ :=
  12845056*x^10 + 943194112*x^9 + 31122997248*x^8 + 607814172672*x^7 + 7780981103616*x^6 + 68233815810048*x^5 +
    415160980993472*x^4 + 1730803936409408*x^3 + 4732369732908048*x^2 + 7664012286703920*x +
    5583396070444500

def c42 (x : ℚ) : ℚ :=
  -917504*x^8 - 55050240*x^7 - 1441800192*x^6 - 21532815360*x^5 - 200606654976*x^4 - 1194066639360*x^3 -
    4435563287008*x^2 - 9403572963120*x - 8713375902000

def c43 (x : ℚ) : ℚ :=
  24576*x^6 + 1179648*x^5 + 23539200*x^4 + 249937920*x^3 + 1489330464*x^2 + 4722135552*x +
    6223839930

def coeff (x : ℚ) : ℕ → ℕ → ℚ
  | 1, 0 => c10 x
  | 0, 1 => -c10 x
  | 2, 0 => c20 x
  | 0, 2 => -c20 x
  | 2, 1 => c21 x
  | 1, 2 => -c21 x
  | 3, 0 => c30 x
  | 0, 3 => -c30 x
  | 3, 1 => c31 x
  | 1, 3 => -c31 x
  | 3, 2 => c32 x
  | 2, 3 => -c32 x
  | 4, 0 => c40 x
  | 0, 4 => -c40 x
  | 4, 1 => c41 x
  | 1, 4 => -c41 x
  | 4, 2 => c42 x
  | 2, 4 => -c42 x
  | 4, 3 => c43 x
  | 3, 4 => -c43 x
  | 1, 1 => c11 x
  | _, _ => 0

theorem skew (x : ℚ) (k u : ℕ) (hk : k ≤ 4) (hu : u ≤ 4) (h : k ≠ 1 ∨ u ≠ 1) :
    coeff x k u = -coeff x u k := by
  interval_cases k <;> interval_cases u <;> first | omega | simp [coeff]

theorem positive {x : ℚ} (hx : 0 ≤ x) : 0 < coeff x 1 1 := by
  change 0 < c11 x
  unfold c11
  positivity

def term (x : ℚ) (k r u : ℕ) : ℚ :=
  coeff x k u * (fall (2*(x+11-r)) (2*u+2) - fall (2*(x+11-(k:ℚ)-2+r)) (2*u+2))

def row (x : ℚ) (k r : ℕ) := ∑ u ∈ range 5, term x k r u

set_option maxHeartbeats 2400000 in
private theorem id12 (x : ℚ) : row x 1 2 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c10,c11,c21,c31,c41]
  ring

set_option maxHeartbeats 2400000 in
private theorem id13 (x : ℚ) : row x 1 3 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c10,c11,c21,c31,c41]
  ring

set_option maxHeartbeats 2400000 in
private theorem id23 (x : ℚ) : row x 2 3 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c20,c21,c32,c42]
  ring

set_option maxHeartbeats 2400000 in
private theorem id24 (x : ℚ) : row x 2 4 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c20,c21,c32,c42]
  ring

set_option maxHeartbeats 2400000 in
private theorem id33 (x : ℚ) : row x 3 3 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c30,c31,c32,c43]
  ring

set_option maxHeartbeats 2400000 in
private theorem id34 (x : ℚ) : row x 3 4 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c30,c31,c32,c43]
  ring

set_option maxHeartbeats 2400000 in
private theorem id35 (x : ℚ) : row x 3 5 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c30,c31,c32,c43]
  ring

set_option maxHeartbeats 2400000 in
private theorem id44 (x : ℚ) : row x 4 4 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c40,c41,c42,c43]
  ring

set_option maxHeartbeats 2400000 in
private theorem id45 (x : ℚ) : row x 4 5 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c40,c41,c42,c43]
  ring

set_option maxHeartbeats 2400000 in
private theorem id46 (x : ℚ) : row x 4 6 = 0 := by
  simp [row,sum_range_succ,term,coeff,fall,c40,c41,c42,c43]
  ring

theorem row_zero (x : ℚ) (k r : ℕ) (hk : 1 ≤ k) (hu : k ≤ 4)
    (hr : r ≤ k+2) (he : k+2 < 2*r) : row x k r = 0 := by
  have : r ≤ 6 := by omega
  interval_cases k <;> interval_cases r <;>
    first
    | omega
    | exact id12 x
    | exact id13 x
    | exact id23 x
    | exact id24 x
    | exact id33 x
    | exact id34 x
    | exact id35 x
    | exact id44 x
    | exact id45 x
    | exact id46 x

#print axioms TasakaFour.Column.Grid.row_zero
end
end TasakaFour.Column.Grid
