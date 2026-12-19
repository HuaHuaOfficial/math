import ReciprocalSums.NumberFields.Primitive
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

/-- Archimedean rectangle only. No divisibility mask, basis completion,
sieving, or ideal primality occurs in this condition. -/
def Window (e : ZBasis (𝓞 E)) (β : 𝓞 E) (t η : ℚ) (H : ℝ) (α : 𝓞 E) : Prop :=
  Inside t η (((dot (dualX e β) (coord e α):ℤ):ℝ) / (orient e β:ℝ) / H)
    (((dot (dualY e) (coord e α):ℤ):ℝ) / (orient e β:ℝ) / H)

theorem lift_window (ho : 0 < orient e β) :
    Window e β t η H (lift β (x,y)) ↔ Inside t η ((x:ℝ)/H) ((y:ℝ)/H) := by
  obtain ⟨hx,hy⟩ := row01 0 e β x y
  change dot (dualX e β) _ = _ at hx
  change dot (dualY e) _ = _ at hy
  have hp : (orient e β:ℝ) ≠ 0 := by exact_mod_cast ho.ne'
  rw [Window,hx,hy,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    mul_div_cancel_left₀ _ hp,mul_div_cancel_left₀ _ hp]

theorem dual_unique (ho : 0 < orient e β)
    (hx : dot (dualX e β) (coord e α) = dot (dualX e β) (coord e ξ))
    (hy : dot (dualY e) (coord e α) = dot (dualY e) (coord e ξ)) : α = ξ := by
  apply coord_injective e
  unfold dot dualX at hx
  unfold dot dualY at hy
  apply Prod.ext <;> apply mul_left_cancel₀ ho.ne' <;> unfold orient det
  · linear_combination (coord e 1).1 * hx + (coord e β).1 * hy
  · linear_combination (coord e 1).2 * hx + (coord e β).2 * hy

theorem dual_nat (ho : 0 < orient e β) (hh : 0 < H)
    (f : Plane) (hd : orient e β ∣ dot f (coord e α))
    (h : 0 < ((dot f (coord e α):ℤ):ℝ) / (orient e β:ℝ) / H) :
    ∃ x : ℕ, dot f (coord e α) = orient e β * (x:ℤ) := by
  have hp : (0:ℝ) < (orient e β:ℝ) := by exact_mod_cast ho
  obtain ⟨z,hz⟩ := hd
  rw [hz,Int.cast_mul,mul_div_cancel_left₀ _ hp.ne'] at h
  have hz' : (0:ℝ) < z := by simpa using (lt_div_iff₀ hh).mp h
  exact ⟨z.toNat, by rw [hz,Int.toNat_of_nonneg (by exact_mod_cast hz'.le)]⟩

theorem window_region (ht : Strict K t η) (ho : 0 < orient e β) (hh : 0 < H)
    (hs : Seed K N L C a b x₀ y₀)
    (hd : α - lift β (x₀,y₀) ∈ gen (fixedMod L C e β:𝓞 E)*c) :
    Window e β t η H α ↔ α ∈ region β L C a b t η H := by
  constructor
  · intro h
    have he (f : Plane) (n : ℕ)
        (hf : dot f (coord e (lift β (x₀,y₀))) = orient e β * (n:ℤ)) :
        orient e β ∣ dot f (coord e α) := by
      have hc := cofac_sub e f (Ideal.mul_le_left hd)
      rw [fixedMod,Nat.cast_mul,Int.natAbs_of_nonneg ho.le,hf] at hc
      exact (dvd_sub_left (dvd_mul_right _ _)).mp (dvd_trans (dvd_mul_left _ _) hc)
    have hi := ht.2 _ _ h
    obtain ⟨x,hx⟩ := dual_nat ho hh _ (he (dualX e β) x₀ (row01 0 e β x₀ y₀).1)
      (hi.1.trans hi.2.1)
    obtain ⟨y,hy⟩ := dual_nat ho hh _ (he (dualY e) y₀ (row01 0 e β x₀ y₀).2) hi.1
    have heq : α = lift β (x,y) :=
      dual_unique ho (hx.trans (row01 0 e β x y).1.symm) (hy.trans (row01 0 e β x y).2.symm)
    rw [heq] at hd h ⊢
    have hr := fixed_red ho hd (dvd_mul_right (L*C) (Nat.factorial 18))
    exact mem_image.mpr ⟨(x,y),(ReciprocalSums.Count.mem_box hh).mpr
      ⟨((ZMod.natCast_eq_natCast_iff x x₀ _).mp (congrArg Prod.fst hr)).trans hs.1,
       ((ZMod.natCast_eq_natCast_iff y y₀ _).mp (congrArg Prod.snd hr)).trans hs.2.1,
       (lift_window ho).mp h⟩,rfl⟩
  · intro h
    obtain ⟨⟨x,y⟩,hw,rfl⟩ := mem_image.mp h
    exact (lift_window ho).mpr ((ReciprocalSums.Count.mem_box hh).mp hw).2.2

theorem pos_lift (hl : RawLocal K N L A B C a b) (ht : Strict K t η) (ho : 0 < orient e β)
    (hh : 0 < H) (z : Ideal (𝓞 E) × 𝓞 E) (hz : z.2 ∈ region β L C a b t η H) :
    lift β (pos e (rows K e β) (denoms A B e β) A z) = z.2 := by
  obtain ⟨⟨j,k⟩,hw,he⟩ := mem_image.mp hz
  have hi := subbox hh _ hw
  have heq : valAt e (rows K e β) (denoms A B e β) z.2 = linearQ K A B (j,k) := by
    funext i
    rw [← he,valAt,row_eval hl ht hh hi ho,Int.toNat_natCast,
      Nat.mul_div_cancel_left _ (den_pos hl ho i)]
  obtain ⟨hj,hk,-⟩ := (ReciprocalSums.Count.mem_box hh).mp hi
  obtain ⟨m,hm,-⟩ := (hl.data j k hj hk).1
  have hd : A ∣ j := Int.natCast_dvd_natCast.mp ⟨m,hm⟩
  unfold pos
  rw [heq,show (A * linearQ K A B (j,k) 0,linearQ K A B (j,k) 1) = (j,k) from
    Prod.ext (Nat.mul_div_cancel' hd) rfl]
  exact he

end ReciprocalSums.PrimesInNumberFields
