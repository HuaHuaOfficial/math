import ReciprocalSums.GaloisActions.CrossGOddBound

/-! Affine tame bounds with the same true two-torsion and Weil symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.OddBound
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.OddBound (Law affine affine_near affine_two by_generators)
open ReciprocalSums.Selmer (Ω Γ ι)
open Filter
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {α β:K} (hα:α≠0) (hm:β≠0) (hl:α≠β) {e c:ℕ}

private theorem point_inj : Function.Injective
    (G5.CTSk.pointHom (ι K) (model_map (α:=α) (β:=β) (ι K) rfl rfl)) := by
  change Function.Injective (base (α:=α) (β:=β))
  intro P R h
  cases P <;> cases R
  · rfl
  · cases h
  · cases h
  · simp only [base,G5.CTSk.onPoints_some,WeierstrassCurve.Affine.Point.some.injEq] at h
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨(ι K).injective h.1,(ι K).injective h.2⟩

include hα hm hl in
theorem max_fixed (p:ℕ) [hp:Fact p.Prime] (ho:p≠2)
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∃c:ℕ,∀e:ℕ,Nat.card {x:Vect α β e // ∀g:Γ K,G5.CTSk.act (stable α β) g x.val=x.val}≤c := by
  letI:=spectralNorm.normedField ℚ_[p] K
  letI:=spectralNorm.normedAlgebra ℚ_[p] K
  letI:IsUltrametricDist K:=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K:=ℚ_[p]) (L:=K))
  letI:ProperSpace K:=FiniteDimensional.proper ℚ_[p] K
  have h₂:‖(2:K)‖=1:=by
    have hc:¬p∣2:=fun hd=>ho ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
    have ha:‖((2:ℕ):ℚ_[p])‖=1:=Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr hc)
    have hd:=spectralNorm_extends (K:=ℚ_[p]) (L:=K) ((2:ℕ):ℚ_[p])
    rw [map_natCast,ha,Nat.cast_ofNat] at hd
    exact hd
  obtain ⟨a,ha⟩:=bounded hα hm hl h₂
  letI:=finite_vectors hα hm hl a
  refine ⟨Nat.card (Vect α β a),fun e=>?_⟩
  have one (x:Vect α β e) (hx:∀g:Γ K,G5.CTSk.act (stable α β) g x.val=x.val) :
      (2:ℕ)^a • x.val=0:=by
    obtain ⟨Q,hQ⟩:=(act_fixed x.val).mp hx
    let j:Points α β→+Geom α β:=G5.CTSk.pointHom (ι K) (model_map (α:=α) (β:=β) (ι K) rfl rfl)
    have hi:Function.Injective j:=point_inj
    have hu:j Q=x.val:=hQ
    have hz:Q∈AddCommGroup.primaryComponent (Points α β) 2:=by
      refine ⟨e,hi ?_⟩
      rw [map_nsmul,map_zero,hu]
      exact x.property
    rw [←hu,←map_nsmul,ha Q hz,map_zero]
  apply Nat.card_le_card_of_injective
    (fun x:{x:Vect α β e // ∀g:Γ K,G5.CTSk.act (stable α β) g x.val=x.val}=> (⟨x.val.val,one x.val x.property⟩:Vect α β a))
  intro x y he
  exact Subtype.ext (Subtype.ext (congrArg (fun t:Vect α β a=>t.val) he))

include hα hm hl in
theorem local_price (p:ℕ) [Fact p.Prime] (ho:p≠2)
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hc:Nat.card {x:Vect α β e // ∀g:Γ K,G5.CTSk.act (stable α β) g x.val=x.val}≤c)
    (z:Γ K→Geom α β) (hz:∀g h,z (g*h)=z g+G5.CTSk.act (stable α β) g (z h))
    (he:∀g,(2:ℕ)^e • z g=0) (hloc:Loc z) :
    ∃x:Geom α β,(2:ℕ)^e • x=0 ∧ ∀g,G5.CTSk.act (stable α β) g x-x=(2:ℕ)^(c^2) • z g := by
  letI:=finite_vectors hα hm hl e
  let w:Γ K→Vect α β e:=fun g=>⟨z g,he g⟩
  have hw:Law (vectors α β e) w:=fun g h=>Subtype.ext (hz g h)
  have hloc':Loc w:=by
    intro g
    filter_upwards [hloc g] with h hh
    exact Subtype.ext hh
  have hc':Nat.card {x:Vect α β e // ∀g:Γ K,vectors α β e g x=x}≤c:=by
    refine le_trans (Nat.card_le_card_of_injective
      (fun x:{x:Vect α β e // ∀g:Γ K,vectors α β e g x=x}=>
        (⟨x.val,fun g=>congrArg Subtype.val (x.property g)⟩:
          {x:Vect α β e // ∀g:Γ K,G5.CTSk.act (stable α β) g x.val=x.val})) ?_) hc
    exact fun _ _ h=>Subtype.ext (congrArg (fun z:{x:Vect α β e // ∀g:Γ K,G5.CTSk.act (stable α β) g x.val=x.val}=>z.val) h)
  obtain ⟨f,t,d,_,hgen,hrel,hroot⟩:=ReciprocalSums.DescentCohomology.Tame.local_generators p ho (affine hw).rangeRestrict
    (affine_near hw hloc' vectors_near) (affine_two hw (vectors_mod_two hα hm hl) (stop (e:=e))) e
  obtain ⟨x,hx⟩:=by_generators hw (stop (e:=e)) hc' f t d hgen hrel
    (weil hα hm hl e) (weil_injective hα hm hl e)
    (weil_step hα hm hl f d (fun z h=>(hroot z h).1)) (fun x y=>by
      simpa only [one_smul] using weil_step hα hm hl t 1 (fun z h=>by rw [(hroot z h).2,pow_one]) x y)
  exact ⟨x.val,x.property,fun g=>congrArg Subtype.val (hx g)⟩


end ReciprocalSums.CrossPrime.Triad.OddBound
end
