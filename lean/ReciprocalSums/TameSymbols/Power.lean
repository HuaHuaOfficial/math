import ReciprocalSums.TameSymbols.Precision
import ReciprocalSums.TameSymbols.Cyclotomic

/-!
# The same cyclotomic comparison action at all available precisions

A single lift P works at every 2-power precision dividing r−1.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open PowerSeries ReciprocalSums.Selmer
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {r : ℕ} [hr : Fact r.Prime]
    {ζ : Ω K} {g : (ZMod r)ˣ} {e : (ZMod r)ˣ → ℕ}

theorem twist_power (k : ℕ) : twist (2^k)=1+X^(2^k) := by
  have h2 : (2:PS)=0 := by
    rw [←map_ofNat (C : ZMod 2 →+* PS),show (2:ZMod 2)=0 by decide,map_zero]
  unfold twist
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_mul,ih,add_sq,h2,zero_mul,zero_mul,add_zero,one_pow]

theorem twist_low {i k : ℕ} (hi : i < 2^k) (m : ℕ) :
    coeff i (twist m)=coeff i (twist (m%(2^k))) := by
  have aux (a b : ℕ) : coeff i (twist (a+2^k*b))=coeff i (twist a) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,←add_assoc,twist_add _ (2^k),twist_power,mul_add,mul_one,
        map_add,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),add_zero,ih]
  exact (congrArg (fun n => coeff i (twist n)) (Nat.mod_add_div m (2^k)).symm).trans (aux _ _)

omit [CharZero K] in
theorem act_power (hζ : IsPrimitiveRoot ζ r) (hg : orderOf g=r-1)
    (he : ∀ u, g^(e u)=u) {n k : ℕ} (hk : 2^k∣r-1) (hn : n<2^k) :
    ActTo n (tameAction hζ e) := by
  refine ⟨fun _ => twist_zero _,?_⟩
  intro i hi
  constructor
  · intro σ
    filter_upwards [cyclo_loc hζ σ] with τ hτ
    rw [tameAction,tameAction,hτ]
  intro σ τ
  rw [tameAction,tameAction,tameAction,←twist_add]
  have ho : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hg];have := hr.out.one_lt;omega)
  have h : e (hζ.autToPow K (σ*τ)) ≡
      e (hζ.autToPow K σ)+e (hζ.autToPow K τ) [MOD 2^k] :=
    (ho.pow_eq_pow_iff_modEq.mp (by rw [pow_add,he,he,he,map_mul])).of_dvd (hg.symm ▸ hk)
  have ht := lt_of_le_of_lt hi hn
  rw [twist_low ht,twist_low ht (e (hζ.autToPow K σ)+e (hζ.autToPow K τ))]
  exact congrArg (fun j => coeff i (twist j)) (show _%(2^k)=_%(2^k) from h)

theorem cyclotomic_power (hr8 : r%8=1) (hζ : IsPrimitiveRoot ζ r)
    {χ : Quad K} (hχ : Cuts (r:K) χ)
    (ha : ∃ a : ZMod r, a^2=2 ∧ ¬IsSquare a) :
    ∃ P : Γ K → PS, (∀ k, 2^k∣r-1 → ∀ n < 2^k, ActTo n P) ∧
      (∀ σ, coeff 1 (P σ)=bits χ σ) ∧
      (∀ F : K →+* ℚ_[2], DyadicAction P F) ∧ ∀ σ, σ ζ=ζ → P σ=1 := by
  obtain ⟨g,e,hg,he,hq⟩ := cyclic_log hr8
  let E : (ZMod r)ˣ → ℕ := fun x => if x=1 then 0 else e x
  have hE (x : (ZMod r)ˣ) : g^(E x)=x := by
    by_cases hx : x=1
    · simp [E,hx]
    simp [E,hx,he]
  refine ⟨tameAction hζ E,fun _ hk _ hn => act_power hζ hg hE hk hn,
    act_linear hr8 hζ hE hq hχ,act_dyadic hr8 hζ hg hE hq ha,?_⟩
  intro σ hσ
  rw [tameAction,fixed_exponent hζ hσ]
  simp [E,twist]

end ReciprocalSums.TameSymbols
