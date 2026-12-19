import ReciprocalSums.LevelStructures.CrossKDSource
import ReciprocalSums.Descent.QuadraticPairs.Panel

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
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (point fixed Exact credit)
variable {V:Type} [CommRing V] [Algebra O V] {α β:ℚ_[2]} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype J] {a:I→V} {s t:G→I}

lemma torsion_at (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (hs:Hand s)
    {g:G} (hg:a (s (g*g))= -1) (x:fixed (rotor hα hm hl ha hs)) (v:V) :
    (2:ℕ) • (x.val v).val=0:=by
  let r:AddAut (Geom α β):={
    toFun:=G5.CTSk.act (stable α β) g
    invFun:=G5.CTSk.act (stable α β) g⁻¹
    left_inv:=fun y=>by rw [←G5.CTSk.act_mul,inv_mul_cancel];cases y <;> rfl
    right_inv:=fun y=>by rw [←G5.CTSk.act_mul,mul_inv_cancel];cases y <;> rfl
    map_add':=fun y z=>map_add (G5.CTSk.actHom (stable α β) g) y z }
  have hr (y:Geom α β) (hy:(2:ℕ) • y=0):r y=y:=
    geom_fixed_of_two hα hm hl y ((two_smul ℕ _).symm.trans hy) g
  apply ReciprocalSums.WeilPairing.Clock.Ribbon.odd_order hr (show (2:ℕ)^e • (x.val v).val=0 from (x.val v).property)
  let f:V→+Geom α β:=(ReciprocalSums.EllipticCurves.layer (Geom α β) e).subtype.comp x.val
  have h:G5.CTSk.act (stable α β) (g*g) (f (a (s (g*g))*v))=f v:=
    congrArg (fun F:Tangent V α β e=>(F v).val) (x.property (g*g))
  rw [hg,neg_one_mul,map_neg,G5.CTSk.act_mul] at h
  change r (r (-f v))=f v at h
  rw [map_neg,map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

lemma fixed_count (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (hs:Hand s)
    (b:Module.Basis J O V) {g:G} (hg:a (s (g*g))= -1) :
    Nat.card (fixed (rotor hα hm hl ha hs)) ≤ 4^Fintype.card J:=by
  let U:Type:={P:Geom α β // P+P=0}
  have hu:Nat.card U=4:=Triad.torsion_card (emb_zero hα) (emb_zero hm) ((ι k).injective.ne hl)
  letI:Finite U:=Nat.finite_of_card_ne_zero (hu.trans_ne (by decide))
  let f:fixed (rotor hα hm hl ha hs)→J→U:=fun x j=>
    ⟨(x.val (b j)).val,(two_smul ℕ _).symm.trans (torsion_at hα hm hl ha hs hg x (b j))⟩
  have hin:Function.Injective f:=by
    intro x y h
    exact Subtype.ext (unique b fun j=>Subtype.ext (congrArg (fun u:U=>u.val) (congrFun h j)))
  have ht:=Nat.card_le_card_of_injective _ hin
  rwa [Nat.card_fun,hu,Nat.card_eq_fintype_card (α:=J)] at ht

namespace Dial
variable [Fintype I] (M:Dial J V)
def voice (a:I→V) (D:Board α β s e):V→+(G→Tangent V α β e):=
  AddMonoidHom.mk' (fun v=>(Dial.source M) a v D) (fun v w=>(Dial.source_scaled M) a v w D)

theorem panel (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a)
    (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {g f:G} (hg:a (s (g*g))= -1) (hf:a (t (f*f))= -1)
    (D:Board α β s e) (E:Board α β t e)
    {r c w:ℕ} (U W:Finset V)
    (hU:2^((e-c)*Fintype.card J)≤U.card) (hW:2^((e-w)*r)≤W.card)
    (hu:∀v∈U,∀z∈U,Exact (rotor hα hm hl ha hs) ((Dial.source M) a (v-z) D)→v=z)
    (hw:∀v∈W,∀z∈W,Exact (rotor hα hm hl ha ht) ((Dial.source M) a (v-z) E)→v=z)
    {ι:Type} (x:ι→G→Tangent V α β e) (hx:∀i,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha hs) (x i))
    (he:∀i v,neutral e (((Dial.pair M) hα hm hl ha hs ht ho).cup (x i) ((Dial.source M) a v E))) :
    ∃φ:ι→Fin (2^(e*(Fintype.card J-r)+6*Fintype.card J+c*Fintype.card J+w*r)),
      ∀i j,φ i=φ j→∃v p,x i-x j=(Dial.source M) a v D+point (rotor hα hm hl ha hs) p:=by
  letI:=finite_tangent M.b hα hm hl e
  exact ((Dial.pair M) hα hm hl ha hs ht ho).taring (F:=(Dial.voice M) a D) (H:=(Dial.voice M) a E) x
    (fun v=>(Dial.source_one M) hα hm hl ha hs v D) (fun v=>(Dial.source_one M) hα hm hl ha ht v E)
    (fun u v=>(Dial.source_neutral M) hα hm hl ha hs ht ho u v D E) hx he U W hu hw
    (credit hU hW (fixed_count hα hm hl ha hs M.b hg)
      (fixed_count hα hm hl ha ht M.b hf) (order_tangent M.b hα hm hl e))
end Dial

end ReciprocalSums.CrossPrime.Triad.Duo
end
