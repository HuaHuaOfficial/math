import DotsCTLeaf

/-!
# Exact stabilization in the transverse degree

Fix the original Galois group, action, and both local conditions. Once
the precision in u reaches 8(a+b), the strict cochains killed by 2^a
and t^(b+1) do not change any further, as literal functions on the
same group, for as long as the cyclic action is defined. No assumption
that the strict groups are flat or of bounded order is used.
-/
set_option autoImplicit false
noncomputable section
namespace DotsCT.Artin
open AstraSelmer (Γ)
open AstraJ
open scoped Classical

variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n l : ℕ}

theorem u_low (hn : 8≤n) (h : Drops m D v I F n)
    (x : Cell m D s v I F a b n) (hx : (2:ℕ) • x=0) (ht : T x=0) :
    (U^8) x=0 := by
  let y : Soc m D s v I F a b n := ⟨x,hx,ht⟩
  apply Subtype.ext
  funext σ i j
  rw [u_power]
  by_cases hi : i=0
  · subst i
    exact short y hn h σ (j+8) (by omega)
  exact upper y σ (by omega) _

theorem vanish (hn : 8≤n) (h : Drops m D v I F n) (k d c : ℕ)
    (x : Cell m D s v I F a b n) (hs : d+c≤k) (h₂ : (2:ℕ)^d • x=0)
    (ht : (T^(c+1)) x=0) : (U^(8*k)) x=0 := by
  induction k generalizing d c x with
  | zero =>
    have he : x=0 := by simpa only [show d=0 by omega,pow_zero,one_smul] using h₂
    rw [he,map_zero]
  | succ k ih =>
    cases d with
    | zero =>
      have he : x=0 := by simpa only [pow_zero,one_smul] using h₂
      rw [he,map_zero]
    | succ d =>
      rw [show 8*(k+1)=8+8*k by omega,pow_add,mul_apply_eq_comp]
      apply u_low hn h
      · rw [←map_nsmul]
        exact ih d c _ (by omega)
          (by rw [←mul_smul,←pow_succ];exact h₂) (by rw [map_nsmul,ht,smul_zero])
      have hp : Commute (T : Module.End ℤ (Cell m D s v I F a b n)) (U^(8*k)) :=
        (show Commute (T : Module.End ℤ (Cell m D s v I F a b n)) U from
          LinearMap.ext commute).pow_right _
      rw [←mul_apply_eq_comp,hp.eq,mul_apply_eq_comp]
      cases c with
      | zero =>
        rw [pow_one] at ht
        rw [ht,map_zero]
      | succ c =>
        exact ih d.succ c _ (by omega) (by rw [←map_nsmul,h₂,map_zero])
          (by rw [←mul_apply_eq_comp,←pow_succ];exact ht)

theorem support_bound (hn : 8≤n) (h : Drops m D v I F n)
    (x : Cell m D s v I F a b n) (σ : Γ K) (i j : ℕ) (hj : 8*(a+b) ≤ j) :
    x.val σ i j=0 := by
  have ht : (T^(b+1)) x=0 := LinearMap.congr_fun t_zero x
  have hv := vanish hn h (a+b) a b x le_rfl (killed x) ht
  have he := congrArg (fun y : Cell m D s v I F a b n => y.val σ i (j-8*(a+b))) hv
  change ((U^(8*(a+b))) x).val σ i (j-8*(a+b))=0 at he
  rwa [u_power,Nat.sub_add_cancel hj] at he

theorem wave_eq {x : Board m D} (σ : Γ K) (hn : n≤l)
    (hx : ∀ i j, n<j → x i j=0) :
    wave s v b n σ x=wave s v b l σ x := by
  funext i j
  rw [wave_apply,wave_apply]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro q _ hq
  have ht := Nat.le_of_not_gt (mt Finset.mem_range.mpr hq)
  rw [hx _ _ (by omega),act_zero,smul_zero]

theorem stable (hl : 8≤l) (h : Drops m D v I F l)
    (h₀ : 8*(a+b)≤n+1) (hn : n≤l) :
    rows m D s v I F a b l=rows m D s v I F a b n := by
  apply le_antisymm
  · intro x hx
    let y : Cell m D s v I F a b l := ⟨x,hx⟩
    have hy (τ : Γ K) (i j : ℕ) (hj : n<j) : x τ i j=0 :=
      support_bound hl h y τ i j (by omega)
    obtain ⟨p,t,c,w,g,z⟩ := hx
    refine ⟨p,fun σ i j h => h.elim (fun e => t σ i j (Or.inl e)) (hy σ i j),
      c,w,g,fun σ τ => ?_⟩
    rw [wave_eq σ hn (hy τ),z]
  intro x hx
  obtain ⟨p,t,c,w,g,z⟩ := hx
  refine ⟨p,fun σ i j h => t σ i j (by omega),c,w,g,fun σ τ => ?_⟩
  rw [←wave_eq σ hn (fun i j hj => t τ i j (Or.inr hj)),z]

end DotsCT.Artin
#print axioms DotsCT.Artin.u_low
#print axioms DotsCT.Artin.vanish
#print axioms DotsCT.Artin.support_bound
#print axioms DotsCT.Artin.stable