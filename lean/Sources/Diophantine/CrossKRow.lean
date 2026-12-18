import DotsCrossKQuarter
import DotsCrossFaces

/-! The three genuine tests after subtraction of the actual fourth
Kummer cocycle of a rational two-torsion point. Nothing is replaced
by a locally soluble class on a different curve. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve (adjusted)
open G5.CTSk DotsCurve.Center AddCommGroup
open AstraSelmer (Γ ι Quad Cuts character cuts_character cuts_one emb_zero)
open scoped Classical

variable {α β x y p Y d : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
  {ξ η ζ δ : Quad ℚ}

theorem binary (hx : Cuts x ξ) (hy : Cuts y η) (hh : EveryChart α β x y) :
    ∃ f : (diagram α β).cycles, ∀ σ, f.val σ=geomTor ha hb hab (ξ σ) (η σ) := by
  let g := signZ ha hb hab (ξ,η)
  have hs := (sel_condition ha hb hab hx hy).mpr ⟨hh.real,hh.finite⟩
  have hl : (diagram α β).locallySplit g.val := (genuine_local g).mpr hs
  have hp : g.val ∈ primaryComponent (Γ ℚ → Geom α β) 2 := by
    refine mem_primaryComponent.mpr ⟨1,?_⟩
    rw [pow_one,two_nsmul]
    exact congrArg Subtype.val (signZ_two ha hb hab (ξ,η))
  exact ⟨⟨g.val,g.property.1,g.property.2,hp,hl⟩,fun _ => rfl⟩

include ha hb hab in
theorem raw_torsion (h : RawTorsion α β x y) :
    ∃ P : Points α β, P+P=0 ∧ pair P=(x,y) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,zero_add _,rfl⟩
  · exact ⟨Ta ha hb hab,t1_double _ _ _,by simp [Ta,pair,adjusted,ha]⟩
  · exact ⟨Tb ha hb hab,tm_double _ _ _,by simp [Tb,pair,adjusted,hb,neg_sub,sub_ne_zero.mpr hab.symm]⟩
  · exact ⟨T₀ ha hb hab,t0_double _ _ _,by simp [T₀,pair,adjusted,ha]⟩

theorem torsion_four (hx : Cuts x ξ) (hy : Cuts y η) (hh : RawTorsion α β x y) :
    ∃ f : (diagram α β).cycles, (diagram α β).cls f=0 ∧ (4:ℕ) • f.val=0 ∧
      (2:ℕ) • f.val=(signZ ha hb hab (ξ,η)).val := by
  obtain ⟨P,hP,hPair⟩ := raw_torsion ha hb hab hh
  obtain ⟨Q,hQ⟩ := halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) (base P)
  obtain ⟨R,hR⟩ := halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) Q
  have hp : R ∈ primaryComponent (Geom α β) 2 := by
    refine mem_primaryComponent.mpr ⟨3,?_⟩
    rw [show (2:ℕ)^3=2*(2*2) by decide,mul_smul,mul_smul,two_nsmul R,hR,two_nsmul Q,hQ,
      two_nsmul,←base_add,hP]
    rfl
  have he : Represents P x y := by
    rw [Represents,hPair]
    exact ⟨by change IsSquare (x/x); rw [div_self hx.ne]; exact IsSquare.one,
      by change IsSquare (y/y); rw [div_self hy.ne]; exact IsSquare.one⟩
  have ht := (represents_iff ha hb hab hx hy hQ).mp he
  let D := diagram α β
  let f : D.cycles := ⟨D.diff R, D.diff_cycle hp⟩
  have hf : (2:ℕ) • f.val=(signZ ha hb hab (ξ,η)).val := by
    change (2:ℕ) • D.diff R=_
    rw [←map_nsmul,two_nsmul R,hR]
    funext σ
    change act (stable α β) σ Q-Q=_
    rw [ht,add_sub_cancel_left]
    rfl
  refine ⟨f,(D.cls_zero f).mpr ⟨R,hp,rfl⟩,?_,hf⟩
  rw [show (4:ℕ)=2*2 by decide,mul_smul,hf,two_nsmul]
  exact congrArg Subtype.val (signZ_two ha hb hab (ξ,η))

theorem first_four (hx : Cuts α ξ) (hy : Cuts (α*(α-β)) η) :
    ∃ f : (diagram α β).cycles, (∀ σ, (4:ℕ) • f.val σ=0) ∧
      ∀ σ, (2:ℕ) • f.val σ=geomTor ha hb hab (ξ σ) (η σ) := by
  obtain ⟨f,_,h4,h2⟩ := torsion_four ha hb hab hx hy (.inr (.inl ⟨rfl,rfl⟩))
  exact ⟨f,fun σ => congrFun h4 σ,fun σ => congrFun h2 σ⟩

/-- A primitive lift from the actual three-root companion. -/
def Elevated (ξ η : Quad ℚ) : Prop :=
  ∃ f : (diagram α β).cycles, (∀ σ, (4:ℕ) • f.val σ=0) ∧
    ∀ σ, (2:ℕ) • f.val σ=geomTor ha hb hab (ξ σ) (η σ)

private theorem quotient_row {x' y' z t : ℚ} (hx : x≠0) (hy : y≠0)
    (hx' : x'≠0) (hy' : y'≠0) (hz : Cuts z ξ) (ht : Cuts t η)
    (h : SquareTag (x/x') (y/y') z t) :
    (signZ ha hb hab (character (Units.mk0 x hx), character (Units.mk0 y hy))).val =
    (signZ ha hb hab (character (Units.mk0 x' hx'), character (Units.mk0 y' hy'))).val +
    (signZ ha hb hab (ξ,η)).val := by
  have ex : character (Units.mk0 x hx)=character (Units.mk0 x' hx')*ξ :=
    ((cuts_character _).eq_iff ((cuts_character _).mul hz)).mpr (by
      change IsSquare (x/(x'*z))
      rw [show x/(x'*z) = x/x'/z by field_simp [hx',hz.ne]]; exact h.1)
  have ey : character (Units.mk0 y hy)=character (Units.mk0 y' hy')*η :=
    ((cuts_character _).eq_iff ((cuts_character _).mul ht)).mpr (by
      change IsSquare (y/(y'*t))
      rw [show y/(y'*t) = y/y'/t by field_simp [hy',ht.ne]]; exact h.2)
  rw [ex,ey]
  exact congrArg Subtype.val (signZ_mul ha hb hab
    (character (Units.mk0 x' hx'), character (Units.mk0 y' hy')) (ξ,η))


theorem eliminate_rows (hd : d≠0) (h : TwistRows α β p Y d)
    (h₁ : Cuts α ξ) (h₂ : Cuts (α*(α-β)) η) (h₃ : Cuts (β*p) ζ) (h₄ : Cuts (-(α-β)*Y) δ)
    (hA : ¬ Elevated (mul_ne_zero hd ha) (mul_ne_zero hd hb)
      (fun he => hab (mul_left_cancel₀ hd he)) ξ η)
    (hC : ¬ Elevated (mul_ne_zero hd ha) (mul_ne_zero hd hb)
      (fun he => hab (mul_left_cancel₀ hd he)) ζ δ)
    (hAC : ¬ Elevated (mul_ne_zero hd ha) (mul_ne_zero hd hb)
      (fun he => hab (mul_left_cancel₀ hd he)) (ξ*ζ) (η*δ)) :
    ∀ z : SelInf (d*α) (d*β), (2:ℕ) • z=0 := by
  have a := mul_ne_zero hd ha
  have b := mul_ne_zero hd hb
  have ab : d*α≠d*β := fun he => hab (mul_left_cancel₀ hd he)
  apply no_four a b ab
  intro f h4
  obtain ⟨x,y,hh,hf⟩ := lift_reading a b ab f h4
  obtain ⟨x',y',hp,hx',hy',hr⟩ := h x y hh
  obtain ⟨g,hg,hg4,hg2⟩ := torsion_four a b ab (cuts_character (Units.mk0 x' hx'))
    (cuts_character (Units.mk0 y' hy')) hp
  have he {s t : ℚ} {φ ψ : Quad ℚ} (hs : Cuts s φ) (ht : Cuts t ψ)
      (htg : SquareTag (x/x') (y/y') s t) :
      (2:ℕ) • f.val=(2:ℕ) • g.val + (signZ a b ab (φ,ψ)).val := by
    rw [hf,hg2]
    exact quotient_row a b ab hh.nx hh.ny hx' hy' hs ht htg
  have lift {s t : ℚ} {φ ψ : Quad ℚ} (hs : Cuts s φ) (ht : Cuts t ψ)
      (htg : SquareTag (x/x') (y/y') s t) : Elevated a b ab φ ψ := by
    refine ⟨f-g,fun σ => ?_,fun σ => ?_⟩
    · exact congrFun (show (4:ℕ) • (f.val-g.val)=0 by rw [smul_sub,h4,hg4,sub_self]) σ
    exact congrFun (show (2:ℕ) • (f.val-g.val)=(signZ a b ab (φ,ψ)).val by
      rw [smul_sub,he hs ht htg,add_sub_cancel_left]) σ
  rcases hr with h0 | ha' | hc' | hac'
  · have hv := he cuts_one cuts_one h0
    have hzero : (signZ a b ab (1,1)).val=0 := by
      funext σ
      change geomTor a b ab 1 1=0
      rw [geomTor,tor11]
    rw [hzero,add_zero] at hv
    obtain ⟨R,hR,heq⟩ := ((diagram (d*α) (d*β)).cls_zero g).mp hg
    refine ⟨(2:ℕ) • R, (primaryComponent _ 2).nsmul_mem hR _,?_⟩
    rw [map_nsmul,heq,hv]
  · exact (hA (lift h₁ h₂ ha')).elim
  · exact (hC (lift h₃ h₄ hc')).elim
  · exact (hAC (lift (h₁.mul h₃) (h₂.mul h₄) hac')).elim

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.binary
#print axioms DotsLift.CrossPrime.Triad.torsion_four
#print axioms DotsLift.CrossPrime.Triad.first_four
#print axioms DotsLift.CrossPrime.Triad.eliminate_rows
