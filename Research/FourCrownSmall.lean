import FourCrownCheck

/-! Checks for the complete homogeneous spaces of degrees 0, 2, 4, 6 and 8,
with any additional common energy exponent. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace D0

def modes : ℕ → Mode
  | _ => ⟨0,0,0⟩

def points : ℕ → Point
  | _ => ⟨1,2,3⟩

def inverses : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 6
  | 3 => 8
  | 4 => 2
  | 5 => 18
  | 6 => 16
  | 7 => 6
  | 8 => 13
  | 9 => 2
  | 10 => 12
  | 11 => 16
  | 12 => 4
  | 13 => 13
  | 14 => 9
  | 15 => 12
  | 16 => 3
  | 17 => 4
  | 18 => 1
  | 19 => 9
  | 20 => 8
  | 21 => 3
  | _ => 18

set_option maxHeartbeats 8000000 in
theorem certificate : check 23 1 modes points inverses = true := by decide +kernel

theorem injective (m : ℕ) (a : Fin 1 → ℂ)
    (h : ∀ b c d, test (dress (expansion m (fun j => modes j.val) a)) b c d = 0) :
    a = 0 :=
  eliminate (p:=23) (by decide) _ _ (check_sound certificate) m a h

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D0.injective
end D0

namespace D1

def modes : ℕ → Mode
  | 0 => ⟨0,1,0⟩
  | _ => ⟨1,0,0⟩

def points : ℕ → Point
  | 0 => ⟨1,2,3⟩
  | _ => ⟨1,3,3⟩

def inverses : ℕ → ℕ
  | 0 => 689858
  | 1 => 694380
  | 2 => 41072
  | 3 => 231460
  | 4 => 280621
  | 5 => 344329
  | 6 => 596236
  | 7 => 374339
  | 8 => 199236
  | 9 => 635073
  | 10 => 82121
  | 11 => 462920
  | 12 => 537667
  | 13 => 665106
  | 14 => 438785
  | 15 => 724390
  | 16 => 397736
  | 17 => 492930
  | 18 => 140690
  | 19 => 172176
  | 20 => 298118
  | 21 => 575789
  | _ => 99618

set_option maxHeartbeats 8000000 in
theorem certificate : check 23 2 modes points inverses = true := by decide +kernel

theorem injective (m : ℕ) (a : Fin 2 → ℂ)
    (h : ∀ b c d, test (dress (expansion m (fun j => modes j.val) a)) b c d = 0) :
    a = 0 :=
  eliminate (p:=23) (by decide) _ _ (check_sound certificate) m a h

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D1.injective
end D1

namespace D2

def modes : ℕ → Mode
  | 0 => ⟨0,2,0⟩
  | 1 => ⟨1,1,0⟩
  | _ => ⟨2,0,0⟩

def points : ℕ → Point
  | 0 => ⟨1,2,3⟩
  | 1 => ⟨1,3,3⟩
  | _ => ⟨1,2,4⟩

def inverses : ℕ → ℕ
  | 0 => 1413452374085
  | 1 => 13336182072576
  | 2 => 9146308243459
  | 3 => 9184054943882
  | 4 => 10136161759234
  | 5 => 4543115234470
  | 6 => 4479963502912
  | 7 => 13335949324583
  | 8 => 9146510477537
  | 9 => 9183921707369
  | 10 => 10136260484491
  | 11 => 4543170613443
  | _ => 4480059016232

set_option maxHeartbeats 8000000 in
theorem certificate : check 13 3 modes points inverses = true := by decide +kernel

theorem injective (m : ℕ) (a : Fin 3 → ℂ)
    (h : ∀ b c d, test (dress (expansion m (fun j => modes j.val) a)) b c d = 0) :
    a = 0 :=
  eliminate (p:=13) (by decide) _ _ (check_sound certificate) m a h

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D2.injective
end D2

namespace D3

def modes : ℕ → Mode
  | 0 => ⟨0,3,0⟩
  | 1 => ⟨1,2,0⟩
  | 2 => ⟨2,1,0⟩
  | 3 => ⟨3,0,0⟩
  | _ => ⟨0,0,1⟩

def points : ℕ → Point
  | 0 => ⟨1,2,3⟩
  | 1 => ⟨1,3,3⟩
  | 2 => ⟨2,3,3⟩
  | 3 => ⟨1,2,4⟩
  | _ => ⟨1,3,4⟩

def inverses : ℕ → ℕ
  | 0 => 13157430157479126687065556376420613
  | 1 => 4320566899767570420776622993494317360
  | 2 => 13718105944153280034516787143940450763
  | 3 => 10848134772321873005269931114596711719
  | 4 => 17953026054444859281362275081727053321
  | 5 => 20276263164788747913253316634548372520
  | 6 => 1501932929591807600998857116779447681
  | 7 => 17616253988383180501659408067040951559
  | 8 => 7987147159148341659162271942151865796
  | 9 => 18775716242321368972211597234223394088
  | 10 => 9477451581053432420798010660216121708
  | 11 => 17633050597326813812417079571651766600
  | 12 => 20565937741938488570475280754881568837
  | 13 => 4299390726244870487771030479799072042
  | 14 => 8155805881093463390017999444763809156
  | 15 => 17616532992455708900032556905329169864
  | _ => 13157429980975964877607115217254821

set_option maxHeartbeats 8000000 in
theorem certificate : check 17 5 modes points inverses = true := by decide +kernel

theorem injective (m : ℕ) (a : Fin 5 → ℂ)
    (h : ∀ b c d, test (dress (expansion m (fun j => modes j.val) a)) b c d = 0) :
    a = 0 :=
  eliminate (p:=17) (by decide) _ _ (check_sound certificate) m a h

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D3.injective
end D3

namespace D4

def modes : ℕ → Mode
  | 0 => ⟨0,4,0⟩
  | 1 => ⟨1,3,0⟩
  | 2 => ⟨2,2,0⟩
  | 3 => ⟨3,1,0⟩
  | 4 => ⟨4,0,0⟩
  | 5 => ⟨0,1,1⟩
  | _ => ⟨1,0,1⟩

def points : ℕ → Point
  | 0 => ⟨1,2,3⟩
  | 1 => ⟨1,3,3⟩
  | 2 => ⟨2,3,3⟩
  | 3 => ⟨1,2,4⟩
  | 4 => ⟨1,3,4⟩
  | 5 => ⟨2,3,4⟩
  | _ => ⟨1,2,5⟩

def inverses : ℕ → ℕ
  | 0 => 9410749318679409738969042482227215914999361979734050196270251303993967619
  | 1 => 21404988267828590373402162924797602130532486703363203805604077609233190292
  | 2 => 26513296419427220747801913796789374575620561035639526126897895441228421457
  | 3 => 14983704246450286776469128658217199412838783781284790711032084622447626451
  | 4 => 18523663876452754726327662118078199602221097554256854267419980186316180839
  | 5 => 15252984626909067133237137220043414324403313785908427634303929947168936210
  | 6 => 2444052304287916722419585658327383065955459544073009407655107313614111089
  | 7 => 39843908753313585646585819663482069407446383671126694650026265518775846961
  | 8 => 66563236647428434961729997459457468410651575909809595912886636893022380
  | 9 => 39559962683120000721810002463486241711867629762504639812732341957509453452
  | 10 => 29351514961803616522039006946129679490316865938343379902363498111341465059
  | 11 => 30231700779309971141967808728902779852759358156377748683325347626640198988
  | 12 => 32471136461789556451610700986385102400959915854926995664981187501814501779
  | 13 => 7682508989037422097065186392437851678744841333977416651714241938060938794
  | 14 => 31839808238504196321343138267131749759190544289992507012870080522024587554
  | 15 => 37526752966653108690598419968700123908259670700800808035393695443492116497
  | 16 => 16363400789235099960443790033665953117044084302122266237555930266763378834
  | 17 => 26524346964066234187038831334438513699075286536427148156804133165071667476
  | 18 => 19561463571830558491236934401611118182573449801775117577444198496232329773
  | 19 => 4123148249160903219174208018574108144340657396358976931285793262525656143
  | 20 => 14211216772743683844830358450495251327610550466813744395608911232383785360
  | 21 => 25569861561752926465713523913963402897342042857797145018686226992537880181
  | _ => 19793568303731816799738773479184006280574299552598074026532176723814195892

set_option maxHeartbeats 8000000 in
theorem certificate : check 23 7 modes points inverses = true := by decide +kernel

theorem injective (m : ℕ) (a : Fin 7 → ℂ)
    (h : ∀ b c d, test (dress (expansion m (fun j => modes j.val) a)) b c d = 0) :
    a = 0 :=
  eliminate (p:=23) (by decide) _ _ (check_sound certificate) m a h

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D4.injective
end D4

end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
