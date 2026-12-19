import ReciprocalSums.LocalOperators.Metric
import ReciprocalSums.Descent.QuadraticPairs.Source
import ReciprocalSums.Descent.QuadraticPairs.Step

/-! The genuine finite primitive ring, not a free substitute of the same rank.
All cardinality bounds apply at the given prime of the selected fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2850000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {m:ℚ_[2]} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype J] {a:I→V} {s t:G→I}

lemma torsion_at (hm:m≠0) (hl:m≠1) (ha:Wave e a) (hs:Hand s)
    {g:G} (hg:a (s (g*g))= -1) (x:fixed (rotor hm hl ha hs)) (v:V) :
    (2:ℕ) • (x.val v).val=0:=by
  let r:AddAut (Geom m):={
    toFun:=act m g
    invFun:=act m g⁻¹
    left_inv:=fun y=>by rw [←act_mul,inv_mul_cancel,act_one]
    right_inv:=fun y=>by rw [←act_mul,mul_inv_cancel,act_one]
    map_add':=fun y z=>map_add (actHom m g) y z }
  have hr (y:Geom m) (hy:(2:ℕ) • y=0):r y=y:=
    geom_fixed_of_two hm hl y ((two_smul ℕ _).symm.trans hy) g
  apply Clock.Ribbon.odd_order hr (show (2:ℕ)^e • (x.val v).val=0 from (x.val v).property)
  let f:V→+Geom m:=(ReciprocalSums.EllipticCurves.layer (Geom m) e).subtype.comp x.val
  have h:act m (g*g) (f (a (s (g*g))*v))=f v:=
    congrArg (fun F:Tangent V m e=>(F v).val) (x.property (g*g))
  rw [hg,neg_one_mul,map_neg,act_mul] at h
  change r (r (-f v))=f v at h
  rw [map_neg,map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

lemma fixed_count (hm:m≠0) (hl:m≠1) (ha:Wave e a) (hs:Hand s)
    (b:Module.Basis J O V) {g:G} (hg:a (s (g*g))= -1) :
    Nat.card (fixed (rotor hm hl ha hs)) ≤ 4^Fintype.card J:=by
  let U:Type:={P:Geom m // P+P=0}
  have hu:Nat.card U=4:=ReciprocalSums.Selmer.torsion_card (emb_zero hm) (emb_one hl)
  letI:Finite U:=Nat.finite_of_card_ne_zero (hu.trans_ne (by decide))
  let f:fixed (rotor hm hl ha hs)→J→U:=fun x j=>
    ⟨(x.val (b j)).val,(two_smul ℕ _).symm.trans (torsion_at hm hl ha hs hg x (b j))⟩
  have hin:Function.Injective f:=by
    intro x y h
    exact Subtype.ext (unique b fun j=>Subtype.ext (congrArg (fun u:U=>u.val) (congrFun h j)))
  have ht:=Nat.card_le_card_of_injective _ hin
  rwa [Nat.card_fun,hu,Nat.card_eq_fintype_card (α:=J)] at ht

namespace Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal
variable {n k h:ℕ} {p:ArithmeticFiber n} (L:Lens p)

def dial (hk:0<k):Dial (L.Index k) (L.space k):=by
  let m:=Classical.choose (L.frame hk)
  have hb:=Classical.choose_spec (L.frame hk)
  let b:=Classical.choose hb
  have hc:=Classical.choose_spec hb
  refine ⟨m,b,Classical.choose hc,fun i j=>?_⟩
  have ht:=Classical.choose_spec hc i j
  by_cases hu:i=j <;> simpa only [m,b,hu,if_true,if_false] using ht

theorem wave (hk:0<k) (e:ℕ) : ∀ᶠ h:ℕ in atTop, Wave e (L.phaseI k h):=
  (L.addresses hk e).mono fun _ hw=>⟨hw.1,hw.2.2⟩

theorem hand (s:G→Address n h) (hs:Loc s) (he:∀g f,s (g*f)=s g+s f) : Hand s:=by
  refine ⟨hs,he,n+1+h,fun g=>?_⟩
  rw [pow_add (2:ℕ) (n+1) h]
  apply Prod.ext
  · rw [Prod.smul_fst,mul_smul]
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul] <;> rfl
  rw [Prod.smul_snd,mul_comm,mul_smul]
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul] <;> rfl

theorem local_good (hm:m≠0) (hl:m≠1) (hk:0<k)
    {s t:G→Address n h} (ha:Wave e (L.phaseI k h)) (hs:Hand s) (ht:Hand t)
    (ho:∀g,s g+t g=0) (g:G) (hg:t (g*g)=(2^n,0)) :
    Good ((dial L hk).pair hm hl ha hs ht ho) ∧
      Nat.card (cycles (rotor hm hl ha hs)) ≤
        (Nat.card (Tangent (L.space k) m e))^2 * 4^(2^n*(L.test.natDegree*k)):=by
  letI:=finite_tangent (dial L hk).b hm hl e
  have u:=actual ((dial L hk).pair hm hl ha hs ht ho)
  refine ⟨u,u.2.2.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  have hf:=fixed_count hm hl ha ht (dial L hk).b (g:=g)
    (by rw [hg,L.phaseI_mid])
  simpa only [Lens.Index,Fintype.card_prod,Fintype.card_fin] using hf

end Physical
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
