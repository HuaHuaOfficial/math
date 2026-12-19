import ReciprocalSums.KummerTheory.AbsoluteBundle

/-! Good reduction and prime-to-q torsion on the marked Legendre
source itself. No list of torsion coordinates, no bound depending on N,
and no rationality of β are required. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.EllipticCurves.CM.RealSlope
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.Diophantine.Division Good WeierstrassCurve
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {q : ℕ} [Fact q.Prime] [CharP k q]
  {β : AA} {u : k} {N : ℕ}

private theorem delta0 (hb : Clean ρ β) : (E β).Δ ≠ 0 :=
  delta_ne hb.1.ne (fun h => hb.2.ne (by rw [h,sub_self]))

omit [Fact q.Prime] in
private theorem delta1 (hq : 2 < q) (hb : Clean ρ β) (h : Sp ρ β u) : (E u).Δ ≠ 0 := by
  have h2 : (2:k) ≠ 0 := by
    intro he
    have hh : ((2:ℕ):k) = 0 := by simpa only [Nat.cast_ofNat] using he
    exact hq.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff k q 2).mp hh))
  rw [discriminant,show (16:k) = 2^4 by norm_num]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ (hb.1.equiv h)))
    (pow_ne_zero _ (hb.2.equiv (spSub (Sp.one ρ) h)))

private theorem square (x : AA) : IsSquare x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by decide)
  exact ⟨y,by rw [←pow_two,hy]⟩

theorem old_group (hq : 2 < q) (hb : Clean ρ β) (h : Sp ρ β u) :
    ∃ f : Points β →+ Points u, ∀ P, Carries ρ P (f P) := by
  apply specialization (ℓ:=q) h (delta0 hb) (delta1 hq hb h)
  exact fun P => half_of_pair hb.1.ne (fun he => hb.2.ne (by rw [he,sub_self])) P
    (square _) (square _)

theorem carry_fixed {g : GI} (hi : Inertia ρ g) (hβ : g β = β)
    {P : Points β} {Q : Points u} (h : Carries ρ P Q) :
    Carries ρ (onPoints g.toRingHom (m:=β) (n:=β) hβ P) Q := by
  obtain ⟨v,hv,hr,rfl,rfl⟩ := h
  choose w hw hw' using fun i => lift_entry
    ((spec ρ (v i)).transfer (σ:=g) (RingHom.id k) hi)
  have he : inc ρ ∘ w = g.toRingHom ∘ (inc ρ ∘ v) := funext hw
  have he' : drop ρ ∘ w = drop ρ ∘ v := funext hw'
  obtain ⟨h₁,h₂⟩ := project_map g.toRingHom (u:=β) (v:=β) hβ hv
  exact ⟨w,by rw [he]; exact h₁,by rw [he']; exact hr,by rw [he]; exact h₂,by rw [he']⟩

theorem odd_zero (hq : 2 < q) (hb : Clean ρ β) (h : Sp ρ β u)
    (ho : Odd N) (hn : ¬q ∣ N) {P : Points β} (ht : N • P = 0)
    (hz : Carries ρ P (0:Points u)) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y he =>
    have hx : x ∈ store ρ := odd_integral hq hb ho hn (Affine.Point.some_ne_zero _) ht
    have hs := ReciprocalSums.EllipticCurves.equation.mp he.1
    have hy2 : y^2 ∈ store ρ := by
      rw [hs]
      exact (store ρ).mul_mem ((store ρ).mul_mem hx
        ((store ρ).sub_mem hx (store ρ).one_mem)) ((store ρ).sub_mem hx hb.1.good)
    have hy : y ∈ store ρ := by
      rcases valuation (ℓ:=q) ρ y with hy|hy
      · exact hy
      by_cases h0 : y = 0
      · exact h0.symm ▸ (store ρ).zero_mem
      have ht' := (store ρ).mul_mem hy2 hy
      rwa [pow_two,mul_assoc,mul_inv_cancel₀ h0,mul_one] at ht'
    obtain ⟨a,ha⟩ := mem_store.mp hx
    obtain ⟨b,hb'⟩ := mem_store.mp hy
    have hr : (E u).Nonsingular a b := by
      rw [←Affine.equation_iff_nonsingular_of_Δ_ne_zero (delta1 hq hb h),
        ReciprocalSums.EllipticCurves.equation,pow_two]
      apply (hb'.mul hb').unique
      rw [←pow_two,hs]
      exact (ha.mul (spSub ha (Sp.one ρ))).mul (spSub ha h)
    exact (Affine.Point.some_ne_zero hr ((at_affine ha hb' he hr).unique hz)).elim

theorem injects_old (hq : 2 < q) (hb : Clean ρ β) (h : Sp ρ β u)
    {f : Points β →+ Points u} (hf : ∀ P, Carries ρ P (f P))
    (hn : ¬q ∣ N) {P : Points β} (ht : N • P = 0) (hz : f P = 0) : P = 0 := by
  have hn₀ : N ≠ 0 := fun he => hn (by rw [he]; exact dvd_zero q)
  obtain ⟨a,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn₀
  have hdq : ¬q ∣ d := fun he => hn (dvd_mul_of_dvd_right he _)
  have he := exact_two h (delta0 hb) (delta1 hq hb h) hf
  have ht' : d • P = 0 := he.inj_tors a (by rw [smul_smul]; exact ht)
    (by rw [map_nsmul,hz,smul_zero])
  exact odd_zero hq hb h hd hdq ht' (by rw [←hz];exact hf _)

theorem fixed_old (hq : 2 < q) (hb : Clean ρ β) {g : GI}
    (hi : Inertia ρ g) (hβ : g β = β)
    {P : Points β} (hn : ¬q ∣ N) (ht : N • P = 0) :
    onPoints g.toRingHom (m:=β) (n:=β) hβ P = P := by
  obtain ⟨u,_,h⟩ := hb.1
  obtain ⟨f,hf⟩ := old_group hq hb h
  let G := pointHom g.toRingHom (m:=β) (n:=β) hβ
  have he : f (G P) = f P := (hf _).unique (carry_fixed hi hβ (hf P))
  change G P = P
  apply sub_eq_zero.mp
  exact injects_old hq hb h hf hn
    (by rw [smul_sub,←map_nsmul,ht,map_zero,sub_zero]) (by rw [map_sub,he,sub_self])

end ReciprocalSums.EllipticCurves.CM.RealSlope
