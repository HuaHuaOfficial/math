import ReciprocalSums.LevelStructures.CrossKDSource
import ReciprocalSums.Descent.QuadraticPairs.Face

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Duo
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology
open ReciprocalSums.EllipticCurves (layer)
open ReciprocalSums.WeilPairing (push times_nat)
open ReciprocalSums.DescentCohomology.Bank OddBound Finset
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial OmegaAdd Hand Wave Mode Pair neutral neutral_iff)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (apply_sum_hom coefficient tariff stepper)
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Integral (pile)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving (Tr Tr_move Tr_map)
variable {V:Type} [CommRing V] [Algebra O V] {e n h:ℕ}
  {J I B:Type} [Fintype J] [AddCommGroup I] [AddCommGroup B]
  {s:G→I} {t:G→B} {a:I→V} {b:B→V} {α β:k}

namespace Board
lemma flux_eq (p:I→+B) [Fintype I] (ht:∀g,p (s g)=t g)
    (D:Board α β s e) (g:G) (i:B) :
    shifted α β t (Tr p _ D.val) g i=Tr p _ (shifted α β s D.val g) i:=by
  change G5.CTSk.actHom (stable α β) g (Tr p _ D.val (i-t g))-Tr p _ D.val i=_
  rw [←ht,←Tr_move,Tr_map]
  rw [show shifted α β s D.val g=(fun j=>G5.CTSk.actHom (stable α β) g (D.val (j-s g)))-D.val from rfl,
    map_sub,Pi.sub_apply]

end Board

namespace Dial
variable (M:Dial J V) [Fintype I] [Fintype B]

omit [Fintype J] in
lemma atom_mod {x y:V} (P:Vect α β e) (hd:(2:V)^e∣x-y) :
    (Dial.atom M) x P=(Dial.atom M) y P:=by
  apply AddMonoidHom.ext
  intro v
  let f:V→+Vect α β e:=AddMonoidHom.mk' (fun z=>M.coeff (v*z) • P)
    (fun _ _=>by rw [mul_add,map_add,add_smul])
  exact residue f hd

theorem source_pile (p:I→+B) (hc:∀i,(2:V)^e∣a i-b (p i))
    (D:Board α β s e) (Y:Board α β t e) (hy:∀g,flux Y g=Tr p _ (flux D g)) (c:V) :
    (Dial.source M) b c Y=(Dial.source M) a c D:=by
  funext g
  let f (i:B):Vect α β e→+Tangent V α β e:=AddMonoidHom.mk' ((Dial.atom M) (c*b i)) ((Dial.atom_linear M) _)
  rw [source,source,hy]
  change (∑i,f i (pile p (flux D g) i))=_
  simp only [pile,map_sum,apply_ite (f _),map_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact ((Dial.atom_mod M) (flux D g i) (show (2:V)^e∣c*a i-c*b (p i) from by
    rw [←mul_sub];exact dvd_mul_of_dvd_right (hc i) c)).symm

end Dial

end ReciprocalSums.CrossPrime.Triad.Duo
end
