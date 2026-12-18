import DotsCrossKChart
import AstraCTLiterature

/-! The split double covering of the original monic equation gives
the actual continuous cocycle on E[2].  No change of ground field or
quadratic twist of E is made. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk WeierstrassCurve Filter
open DotsCurve (adjusted)
open AstraSelmer (Ω Γ ι Quad Cuts sign sign_one sign_inj radial_map action_iff_square emb_zero)
open scoped Classical Topology

variable {k L : Type} [Field k] [Field L] {α β a b : k} {A B : L}

theorem model_map (f : k →+* L) (ha : f α=A) (hb : f β=B) :
    (E α β).map f = E A B := by
  ext <;> simp [E,ha,hb]

theorem stable (α β : k) : Stable (k:=k) (E (ι k α) (ι k β)) :=
  fun σ => model_map σ.toRingHom (σ.commutes α) (σ.commutes β)

abbrev Geom (α β : k) := Points (ι k α) (ι k β)

def base (P : Points α β) : Geom α β :=
  onPoints (ι k) (model_map (α:=α) (β:=β) (ι k) rfl rfl) P

theorem act_base (σ : Γ k) (P : Points α β) : act (stable α β) σ (base P) = base P := by
  cases P with
  | zero => rfl
  | some x y h =>
    erw [base,onPoints_some,act_some,Affine.Point.some.injEq]
    exact ⟨σ.commutes x,σ.commutes y⟩

theorem act_fixed [CharZero k] (P : Geom α β) :
    (∀ σ : Γ k, act (stable α β) σ P = P) ↔ ∃ Q : Points α β, base Q = P := by
  refine ⟨?_,by rintro ⟨Q,rfl⟩; exact fun σ => act_base σ Q⟩
  intro h
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hx =>
    have hp (σ : Γ k) : σ x = x ∧ σ y = y := by
      have he := h σ
      erw [act_some,Affine.Point.some.injEq] at he
      exact he
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) x).mpr
      (fun σ => (hp σ).1)
    obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) y).mpr
      (fun σ => (hp σ).2)
    subst x
    subst y
    exact ⟨.some u v ((nonsingular (ι k) u v (model_map (α:=α) (β:=β) (ι k) rfl rfl)).mp hx),rfl⟩


theorem base_pair [DecidableEq k] (P : Points α β) :
    pair (base P) = (ι k (pair P).1,ι k (pair P).2) := by
  cases P with
  | zero =>
    change ((1:Ω k),1)=(ι k 1,ι k 1)
    rw [map_one]
  | some x y h =>
    simp only [base,onPoints_some,pair_some,adjusted,←map_mul,←map_sub,
      map_eq_zero_iff _ (ι k).injective,apply_ite (ι k)]

theorem roots_map [DecidableEq k] [DecidableEq L] (f : k →+* L)
    (ha : f α=A) (hb : f β=B) (R : Points α β) :
    roots (onPoints f (model_map f ha hb) R) = (f (roots R).1,f (roots R).2) := by
  cases R with
  | zero =>
    change ((1:L),1)=(f 1,f 1)
    rw [map_one]
  | some x y he =>
    rw [onPoints_some,roots_some,roots_some]
    simp only [←ha,←hb,←map_sub,←map_mul,radial_map]

theorem roots_act (σ : Γ k) (R : Geom α β) :
    roots (act (stable α β) σ R) = (σ (roots R).1,σ (roots R).2) :=
  roots_map σ.toRingHom (σ.commutes α) (σ.commutes β) R

variable [CharZero k] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) {χ ψ : Quad k}

def geomTor (u v : ℤˣ) : Geom α β := torsion (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) u v

theorem geomTor_double (u v : ℤˣ) : geomTor ha hb hab u v + geomTor ha hb hab u v = 0 :=
  torsion_double _ _ _ u v

theorem geomTor_fixed (σ : Γ k) (u v : ℤˣ) :
    act (stable α β) σ (geomTor ha hb hab u v) = geomTor ha hb hab u v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [geomTor,T₀,Ta,Tb,ι]

include ha hb hab in
theorem geom_fixed_of_two (R : Geom α β) (hr : R+R=0) (σ : Γ k) : act (stable α β) σ R = R := by
  obtain ⟨u,v,rfl⟩ := torsion_surjective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) R hr
  exact geomTor_fixed ha hb hab σ u v

theorem roots_action_iff (R : Geom α β) (σ : Γ k) (hs : act (stable α β) σ (R+R) = R+R)
    (u v : ℤˣ) :
    act (stable α β) σ R = R+geomTor ha hb hab u v ↔
    σ (roots R).1 = sign (Ω k) u * (roots R).1 ∧
    σ (roots R).2 = sign (Ω k) v * (roots R).2 := by
  have htwo : act (stable α β) σ R - R + (act (stable α β) σ R - R) = 0 := by
    rw [sub_add_sub_comm,←act_add,hs,sub_self]
  obtain ⟨c,d,he⟩ := torsion_surjective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) _ htwo
  have hsigma : act (stable α β) σ R = R + geomTor ha hb hab c d := by
    rw [geomTor,he]
    abel
  have ht : roots (act (stable α β) σ R) =
      (sign (Ω k) c * (roots R).1,sign (Ω k) d * (roots R).2) := by
    by_cases hr : R+R=0
    · have hf := geom_fixed_of_two ha hb hab R hr σ
      rw [hf,sub_self] at he
      obtain ⟨rfl,rfl⟩ := (torsion_eq_zero (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab)).mp he
      rw [hf,sign_one,one_mul,one_mul]
    rw [hsigma]
    exact translate_torsion _ _ _ R hr c d
  rw [roots_act] at ht
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ht
  obtain ⟨hn,hp⟩ := roots_ne (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) R
  rw [hsigma,add_right_inj]
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := torsion_injective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) h
    exact ⟨h₁,h₂⟩
  rintro ⟨hc,hd⟩
  have hcu := sign_inj (Ω k) (mul_right_cancel₀ hn (h₁.symm.trans hc))
  have hdv := sign_inj (Ω k) (mul_right_cancel₀ hp (h₂.symm.trans hd))
  rw [hcu,hdv]

def Trivial (χ ψ : Quad k) : Prop :=
  ∃ R : Geom α β, ∀ σ : Γ k, act (stable α β) σ R = R + geomTor ha hb hab (χ σ) (ψ σ)

theorem represents_iff [DecidableEq k] (hχ : Cuts a χ) (hψ : Cuts b ψ)
    {P : Points α β} {R : Geom α β} (hR : R+R=base P) :
    Represents P a b ↔ ∀ σ : Γ k, act (stable α β) σ R = R + geomTor ha hb hab (χ σ) (ψ σ) := by
  have hs (σ : Γ k) : act (stable α β) σ (R+R) = R+R := by rw [hR,act_base]
  have h := roots_sq R
  rw [hR,base_pair] at h
  obtain ⟨h1,h2⟩ := roots_ne (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) R
  simp_rw [fun σ => roots_action_iff ha hb hab R σ (hs σ) (χ σ) (ψ σ)]
  rw [forall_and,action_iff_square hχ h1 h.1,action_iff_square hψ h2 h.2]
  rfl

theorem split_iff_trivial (hχ : Cuts a χ) (hψ : Cuts b ψ) :
    SplitChart α β a b ↔ Trivial ha hb hab χ ψ := by
  rw [point_iff ha hb hab hχ.ne hψ.ne]
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨R,hR⟩ := halve (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) (base P)
    exact ⟨R,(represents_iff ha hb hab hχ hψ hR).mp hP⟩
  rintro ⟨R,hR⟩
  have hfix : ∀ σ : Γ k, act (stable α β) σ (R+R)=R+R := by
    intro σ
    rw [act_add,hR,add_add_add_comm,geomTor_double,add_zero]
  obtain ⟨P,hP⟩ := (act_fixed _).mp hfix
  exact ⟨P,(represents_iff ha hb hab hχ hψ hP.symm).mpr hR⟩

omit [CharZero k] in
private theorem char_eventually (χ : Quad k) : ∀ᶠ σ : Γ k in 𝓝 1, χ σ=1 := by
  have h : Tendsto χ (𝓝 1) (𝓝 1) := by
    have hc : Continuous χ := χ.continuous
    simpa only [ContinuousAt,map_one] using hc.continuousAt (x:=1)
  exact h.eventually ((isOpen_discrete ({1} : Set ℤˣ)).mem_nhds (by rfl : (1:ℤˣ) ∈ ({1} : Set ℤˣ)))

def signZ (z : Quad k × Quad k) : ZOne (stable α β) :=
  ⟨fun σ => geomTor ha hb hab (z.1 σ) (z.2 σ),by
    constructor
    · intro σ τ
      dsimp only
      rw [geomTor_fixed,add_comm,map_mul,map_mul]
      exact torsion_mul _ _ _ _ _ _ _
    filter_upwards [char_eventually z.1,char_eventually z.2] with σ h1 h2
    rw [h1,h2,geomTor,tor11]⟩

theorem signZ_apply (z : Quad k × Quad k) (σ : Γ k) :
    (signZ ha hb hab z).val σ = geomTor ha hb hab (z.1 σ) (z.2 σ) := rfl

theorem signZ_mul (z w : Quad k × Quad k) :
    signZ ha hb hab (z*w) = signZ ha hb hab z + signZ ha hb hab w := by
  apply Subtype.ext
  funext σ
  exact torsion_mul (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) (z.1 σ) (z.2 σ) (w.1 σ) (w.2 σ)

theorem signZ_two (z : Quad k × Quad k) : signZ ha hb hab z + signZ ha hb hab z = 0 := by
  apply Subtype.ext
  funext σ
  exact geomTor_double ha hb hab (z.1 σ) (z.2 σ)

theorem signZ_injective : Function.Injective (signZ ha hb hab) := by
  intro z w h
  have he (σ : Γ k) : z.1 σ = w.1 σ ∧ z.2 σ = w.2 σ :=
    torsion_injective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab)
      (congrFun (congrArg Subtype.val h) σ)
  exact Prod.ext (ContinuousMonoidHom.ext fun σ => (he σ).1)
    (ContinuousMonoidHom.ext fun σ => (he σ).2)

theorem signZ_recover (f : ZOne (stable α β)) (h : f+f=0) :
    ∃ z : Quad k × Quad k, signZ ha hb hab z=f := by
  have ex (σ : Γ k) : ∃ w : ℤˣ × ℤˣ, geomTor ha hb hab w.1 w.2 = f.val σ := by
    have ht : f.val σ + f.val σ = 0 := congrFun (congrArg Subtype.val h) σ
    obtain ⟨u,v,he⟩ := torsion_surjective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) _ ht
    exact ⟨(u,v),he⟩
  choose z hz using ex
  have hi {x y : ℤˣ × ℤˣ} (he : geomTor ha hb hab x.1 x.2 = geomTor ha hb hab y.1 y.2) :
      x=y := Prod.ext (torsion_injective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) he).1
        (torsion_injective (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab) he).2
  have h0 (σ : Γ k) (hσ : f.val σ = 0) : z σ = 1 :=
    hi ((hz σ).trans (hσ.trans (tor11 _ _ _).symm))
  have h1 : z 1=1 := h0 1 (mem_of_mem_nhds (continuous_near_one f))
  let F : Γ k →* ℤˣ × ℤˣ := {
    toFun := z
    map_one' := h1
    map_mul' := by
      intro σ τ
      apply hi
      rw [hz,cocycle,←hz τ,←hz σ,geomTor_fixed,add_comm]
      exact (torsion_mul (emb_zero ha) (emb_zero hb) ((ι k).injective.ne hab)
        (z σ).1 (z σ).2 (z τ).1 (z τ).2).symm }
  have hc : Continuous F := by
    apply continuous_of_continuousAt_one F
    rw [ContinuousAt,map_one]
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x:=(1:ℤˣ × ℤˣ)))
    filter_upwards [continuous_near_one f] with σ hσ
    exact (h0 σ hσ).symm
  let χ : Quad k := ⟨(MonoidHom.fst ℤˣ ℤˣ).comp F,continuous_fst.comp hc⟩
  let ψ : Quad k := ⟨(MonoidHom.snd ℤˣ ℤˣ).comp F,continuous_snd.comp hc⟩
  exact ⟨(χ,ψ),Subtype.ext (funext hz)⟩


theorem split_iff_class (hχ : Cuts a χ) (hψ : Cuts b ψ) :
    SplitChart α β a b ↔ cl (stable α β) (signZ ha hb hab (χ,ψ))=0 := by
  rw [split_iff_trivial ha hb hab hχ hψ,cl_zero_iff]
  exact exists_congr (fun _ => forall_congr' fun _ => sub_eq_iff_eq_add'.symm)

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.split_iff_class
#print axioms DotsLift.CrossPrime.Triad.signZ_recover
#print axioms DotsLift.CrossPrime.Triad.signZ_injective
