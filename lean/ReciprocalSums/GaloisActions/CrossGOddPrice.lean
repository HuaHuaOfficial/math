import ReciprocalSums.LevelStructures.CrossKActual
import ReciprocalSums.LevelStructures.CrossKSign
import ReciprocalSums.DescentCohomology.CTOddPrice

/-! The full dyadic torsion of the actual split cubic and its Weil dual. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.OddBound
open ReciprocalSums.EllipticCurves (byTwo layer_growth)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer (Ω Γ ι emb_zero)
open Filter
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {α β:K} (hα:α≠0) (hm:β≠0) (hl:α≠β) {e:ℕ}

abbrev Vect (α β:K) (e:ℕ) := ReciprocalSums.DescentCohomology.Bank.Cap (Geom α β) e

include hα hm hl in
theorem finite_vectors (e:ℕ) : Finite (Vect α β e) := by
  have hk:Nat.card (byTwo (Geom α β)).ker=4:=by
    let f:(byTwo (Geom α β)).ker ≃ {P:Geom α β // P+P=0}:=
      {toFun:=fun x=>⟨x.val,(two_smul ℕ x.val).symm.trans x.property⟩
       invFun:=fun x=>⟨x.val,(two_smul ℕ x.val).trans x.property⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl}
    exact (Nat.card_congr f).trans (Triad.torsion_card (emb_zero hα) (emb_zero hm) ((ι K).injective.ne hl))
  let _ : Finite (byTwo (Geom α β)).ker:=Nat.finite_of_card_ne_zero (hk.trans_ne (by decide))
  exact (layer_growth (Geom α β) e).1

def vectors (α β:K) (e:ℕ) : Γ K →* AddMonoid.End (Vect α β e) where
  toFun g:=AddMonoidHom.mk' (fun x:Vect α β e=>⟨G5.CTSk.actHom (stable α β) g x.val,by
    change (2:ℕ)^e • G5.CTSk.actHom (stable α β) g x.val=0
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]⟩)
    (fun x y=>Subtype.ext (map_add (G5.CTSk.actHom (stable α β) g) x.val y.val))
  map_one':=by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change G5.CTSk.act (stable α β) 1 x.val = x.val
    cases x.val <;> rfl
  map_mul' g h:=by apply AddMonoidHom.ext;intro x;exact Subtype.ext (G5.CTSk.act_mul (h:=stable α β) g h x.val)

theorem vectors_near (x:Vect α β e) : Loc (fun g=>vectors α β e g x) := by
  intro σ
  have hc:Tendsto (fun τ:Γ K=>σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h:Continuous (fun τ:Γ K=>σ⁻¹ * τ):=by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (G5.CTSk.act_stabilizer (stable α β) x.val)] with τ ht
  apply Subtype.ext
  change G5.CTSk.act (stable α β) τ x.val=G5.CTSk.act (stable α β) σ x.val
  have he:=G5.CTSk.act_mul (h:=stable α β) σ (σ⁻¹*τ) x.val
  rwa [mul_inv_cancel_left,ht] at he

include hα hm hl in
theorem vectors_mod_two (g:Γ K) (x:Vect α β e) (hx:(2:ℕ) • x=0) :
    vectors α β e g x=x :=
  Subtype.ext (geom_fixed_of_two hα hm hl x.val
    ((two_smul ℕ x.val).symm.trans (congrArg Subtype.val hx)) g)

def weil (e:ℕ) : Vect α β e →+ (Vect α β e →+ Additive (Ω K)ˣ) :=
  AddMonoidHom.mk' (fun x:Vect α β e=>AddMonoidHom.mk'
    (fun y:Vect α β e=>Additive.ofMul (pairing hα hm hl e x.val y.val))
    (fun y z=>congrArg Additive.ofMul
      (bi_right hα hm hl (a:=e) (P:=x.val) (Q:=y.val) (R:=z.val)
        x.property y.property z.property)))
    (fun x y=>AddMonoidHom.ext (fun z=>congrArg Additive.ofMul
      (bi_left hα hm hl (a:=e) (P:=x.val) (Q:=y.val) (R:=z.val)
        x.property y.property z.property)))

theorem weil_injective (e:ℕ) : Function.Injective (weil hα hm hl e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  change x.val=0
  by_contra h
  obtain ⟨Q,hQ,hn⟩:=separate hα hm hl (a:=e) (P:=x.val) x.property h
  exact hn (congrArg Additive.toMul (DFunLike.congr_fun hx (⟨Q,hQ⟩:Vect α β e)))

theorem weil_step (f:Γ K) (d:ℕ) (hf:∀z:Ω K,z^(2^e:ℕ)=1→f z=z^d)
    (x y:Vect α β e) : weil hα hm hl e (vectors α β e f x) (vectors α β e f y)=d • weil hα hm hl e x y := by
  apply Additive.toMul.injective
  change pairing hα hm hl e (G5.CTSk.act (stable α β) f x.val) (G5.CTSk.act (stable α β) f y.val)=pairing hα hm hl e x.val y.val^d
  rw [←equivariant]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  apply hf
  rw [←Units.val_pow_eq_pow_val,root hα hm hl (P:=x.val) (Q:=y.val) x.property y.property]
  rfl

end ReciprocalSums.CrossPrime.Triad.OddBound
end
open ReciprocalSums.CrossPrime.Triad.OddBound
