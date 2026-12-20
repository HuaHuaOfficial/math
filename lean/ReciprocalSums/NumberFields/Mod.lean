import ReciprocalSums.NumberFields.Seed
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

theorem cofac_sub (e : ZBasis (𝓞 E)) (f : Plane)
    (hd : α-ξ ∈ gen (m:𝓞 E)) :
    (m:ℤ) ∣ dot f (coord e α) - dot f (coord e ξ) := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hd
  have he := congrArg (fun w => dot f (coord e w)) hz
  simp only [coord_sub,coord_nat,dot,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at he
  refine ⟨dot f (coord e z),?_⟩
  unfold dot
  linear_combination he

theorem coord_mod (e : ZBasis (𝓞 E))
    (hd : lift β (x,y) - lift β (x₀,y₀) ∈ gen (m:𝓞 E)) :
    (m:ℤ) ∣ orient e β * ((x:ℤ)-x₀) ∧ (m:ℤ) ∣ orient e β * ((y:ℤ)-y₀) := by
  obtain ⟨hx,hy⟩ := row01 0 e β x y
  obtain ⟨hx₀,hy₀⟩ := row01 0 e β x₀ y₀
  rw [mul_sub,mul_sub,← hx,← hx₀,← hy,← hy₀]
  exact ⟨cofac_sub e _ hd,cofac_sub e _ hd⟩

theorem lift_congr (β : 𝓞 E)
    (hx : x ≡ x₀ [MOD m]) (hy : y ≡ y₀ [MOD m]) :
    lift β (x,y) - lift β (x₀,y₀) ∈ gen (m:𝓞 E) := by
  obtain ⟨u,hu⟩ := Nat.modEq_iff_dvd.mp hx.symm
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp hy.symm
  rw [gen,Ideal.mem_span_singleton]
  refine ⟨(u:𝓞 E)+(v:𝓞 E)*β,?_⟩
  have hu' : (x:𝓞 E) - x₀ = m*u := by exact_mod_cast hu
  have hv' : (y:𝓞 E) - y₀ = m*v := by exact_mod_cast hv
  simp only [lift,zsmul_eq_mul,Int.cast_natCast,mul_one]
  linear_combination hu' + β * hv'

theorem fixed_red (ho : 0 < orient e β)
    (hd : lift β (x,y) - lift β (x₀,y₀) ∈ gen (fixedMod L C e β:𝓞 E)*c)
    (hp : p∣L*C*Nat.factorial 18) :
    red p (x,y) = red p (x₀,y₀) := by
  obtain ⟨hx,hy⟩ := coord_mod e (Ideal.mul_le_left hd)
  simp only [fixedMod,Nat.cast_mul,Int.natAbs_of_nonneg ho.le] at hx hy
  have h (n j : ℕ) (h' : (L:ℤ)*C*Nat.factorial 18*orient e β ∣
      orient e β*((n:ℤ)-j)) : (n:ZMod p)=(j:ZMod p) := by
    rw [mul_comm _ (orient e β)] at h'
    have h₀ := (mul_dvd_mul_iff_left ho.ne').mp h'
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd]
    exact dvd_trans (by exact_mod_cast hp : (p:ℤ) ∣ (L:ℤ)*C*Nat.factorial 18) h₀
  exact Prod.ext (h x x₀ hx) (h y y₀ hy)

theorem mod_of_lift (ho : 0 < orient e β) (hc : m.Coprime (orient e β).natAbs)
    (hd : lift β (x,y) - lift β (x₀,y₀) ∈ gen (m:𝓞 E)) :
    red m (x,y) = red m (x₀,y₀) := by
  obtain ⟨hx,hy⟩ := coord_mod e hd
  have hcop : IsCoprime (m:ℤ) (orient e β) := by
    simpa only [Int.natAbs_of_nonneg ho.le] using (hc.cast : IsCoprime (m:ℤ) _)
  have h (n j : ℕ) (h' : (m:ℤ) ∣ orient e β*((n:ℤ)-j)) :
      (n:ZMod m)=(j:ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd]
    exact hcop.dvd_of_dvd_mul_left h'
  exact Prod.ext (h x x₀ hx) (h y y₀ hy)

theorem gen_prod (E : Type) [Field E] [NumberField E] (m k : ℕ) :
    gen (↑(m*k):𝓞 E) = gen (m:𝓞 E)*gen (k:𝓞 E) := by
  rw [gen,gen,gen,Nat.cast_mul,Ideal.span_singleton_mul_span_singleton]

theorem old_part (β : 𝓞 E) (a b C m : ℕ) :
    gen (↑(m*C):𝓞 E) ≤ gen (m:𝓞 E)*anchor β a b C := by
  rw [gen_prod]
  exact Ideal.mul_mono le_rfl le_sup_right

theorem split_residue (hc : (m*C).Coprime k)
    (hseed : ζ-ξ ∈ gen (m:𝓞 E)*anchor β a b C) (α : 𝓞 E) :
    α-ζ ∈ gen (↑(m*k):𝓞 E)*anchor β a b C ↔
      α-ξ ∈ gen (m:𝓞 E)*anchor β a b C ∧ α-ζ ∈ gen (k:𝓞 E) := by
  have hsum : gen (↑(m*C):𝓞 E) ⊔ gen (k:𝓞 E) = ⊤ :=
    (Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc.cast
  have hcop : IsCoprime (gen (m:𝓞 E)*anchor β a b C) (gen (k:𝓞 E)) :=
    Ideal.isCoprime_iff_sup_eq.mpr (top_unique (hsum.ge.trans
      (sup_le_sup_right (old_part (E:=E) β a b C m) _)))
  rw [gen_prod,mul_right_comm,Ideal.mul_eq_inf_of_isCoprime hcop]
  change _ ∧ _ ↔ _ ∧ _
  apply and_congr_left
  intro _
  constructor
  · intro h
    simpa only [sub_add_sub_cancel] using Ideal.add_mem _ h hseed
  · intro h
    have hi := Ideal.sub_mem _ h hseed
    rw [sub_sub_sub_cancel_right] at hi
    exact hi

end ReciprocalSums.PrimesInNumberFields
