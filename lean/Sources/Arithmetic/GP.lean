import AstraGowers

/-! Recovery of ordinary Gowers moments from independent pairs of weighted
directions, with their actual collision costs. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

variable {G U : Type*} [AddCommGroup G] [Fintype G]

theorem gowers_le_one (r : ℕ) {f : G → ℂ} (hf : OneBound f) :
    gowers r f ≤ 1 := by
  induction r generalizing f with
  | zero =>
    rw [gowers]
    exact pow_le_one₀ (norm_nonneg _) (avg_le_one _ univ_nonempty f (fun _ _ => hf _))
  | succ r ih =>
    rw [gowers]
    exact expect_le univ_nonempty fun a _ =>
      expect_le univ_nonempty fun b _ => ih (hf.diff a b)

theorem law_cs (H : Finset U) (π : U → G) (C : G → G → ℝ)
    (h0 : ∀ a b, 0 ≤ C a b) (h1 : ∀ a b, C a b ≤ 1) :
    (𝔼 h ∈ H, 𝔼 k ∈ H, C (π h) (π k)) ^ 2 ≤
      collision H π ^ 2 * (𝔼 a, 𝔼 b, C a b) := by
  have hm : (𝔼 h ∈ H, 𝔼 k ∈ H, C (π h) (π k)) =
      𝔼 a, 𝔼 b, (mass H π a * mass H π b) * C a b := by
    rw [mass_avg H π (fun a => 𝔼 k ∈ H, C a (π k))]
    refine expect_congr rfl fun a _ => ?_
    rw [mass_avg H π (C a),mul_expect]
    simp_rw [mul_assoc]
  rw [hm]
  have hc := expect_mul_sq_le_sq_mul_sq (univ ×ˢ (univ : Finset G))
    (fun z : G × G => mass H π z.1 * mass H π z.2) (fun z => C z.1 z.2)
  simp only [expect_product,mul_pow,← mul_expect,← expect_mul] at hc
  refine hc.trans ?_
  rw [sq (collision H π)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg _)
  refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
  rw [sq]
  exact mul_le_of_le_one_left (h0 a b) (h1 a b)

def mixed (H : Finset U) (r : ℕ) : List (U → G) → (G → ℂ) → ℝ
  | [], f => gowers r f
  | v::L, f => 𝔼 h ∈ H, 𝔼 k ∈ H, mixed H r L (diff (v h) (v k) f)

def loss (H : Finset U) : List (U → G) → ℝ
  | [] => 1
  | v::L => loss H L ^ 2 * collision H v ^ 2

theorem mixed_nonneg (H : Finset U) (r : ℕ) (L : List (U → G)) (f : G → ℂ) :
    0 ≤ mixed H r L f := by
  induction L generalizing f with
  | nil => exact gowers_nonneg _ _
  | cons v L ih =>
    rw [mixed]
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => ih _

theorem mixed_le_gowers (H : Finset U) (hH : H.Nonempty) (r : ℕ)
    (L : List (U → G)) {f : G → ℂ} (hf : OneBound f) :
    mixed H r L f ^ (2^L.length) ≤ loss H L * gowers (r + L.length) f := by
  induction L generalizing f with
  | nil => simp [mixed,loss]
  | cons v L ih =>
    let F := fun h k => diff (v h) (v k) f
    let C := fun a b => gowers (r + L.length) (diff a b f)
    have hc : (𝔼 h ∈ H, 𝔼 k ∈ H, C (v h) (v k))^2 ≤
        collision H v ^ 2 * gowers (r + L.length + 1) f :=
      law_cs H v C (fun a b => gowers_nonneg _ _) (fun a b => gowers_le_one _ (hf.diff a b))
    have hp : mixed H r (v::L) f ^ (2^L.length) ≤
        loss H L * (𝔼 h ∈ H, 𝔼 k ∈ H, C (v h) (v k)) := by
      rw [mixed]
      simp_rw [mul_expect]
      refine (avg_pow_two H hH _ L.length).trans ?_
      exact expect_le_expect fun h _ =>
        (avg_pow_two H hH (fun k => mixed H r L (F h k)) L.length).trans
          (expect_le_expect fun k _ => ih (hf.diff (v h) (v k)))
    rw [List.length_cons,pow_succ (2:ℕ),pow_mul,loss,Nat.add_succ]
    refine (pow_le_pow_left₀ (pow_nonneg (mixed_nonneg _ _ _ _) _) hp 2).trans ?_
    rw [mul_pow,mul_assoc (loss H L ^ 2)]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

omit [AddCommGroup G] in
theorem loss_le (H : Finset U) (L : List (U → G)) {D : ℝ}
    (hd : ∀ v ∈ L, collision H v ≤ D) :
    loss H L ≤ D ^ (2*(2^L.length - 1)) := by
  induction L with
  | nil => simp [loss]
  | cons v L ih =>
    have hn : 0 ≤ loss H L := by cases L <;> simp only [loss] <;> positivity
    have hc : 0 ≤ collision H v := expect_nonneg fun _ _ => sq_nonneg _
    have h0 := ih (fun w hw => hd w (List.mem_cons_of_mem _ hw))
    rw [loss,List.length_cons]
    have he : 2*(2^(L.length+1)-1) = 2*(2^L.length-1)*2+2 := by
      have hp : 0 < (2:ℕ)^L.length := by positivity
      rw [pow_succ]
      omega
    rw [he,pow_add,pow_mul D (2*(2^L.length-1)) 2]
    exact mul_le_mul (pow_le_pow_left₀ hn h0 2)
      (pow_le_pow_left₀ hc (hd v (List.mem_cons_self ..)) 2) (sq_nonneg _) (sq_nonneg _)

end AstraMean
#check AstraMean.mixed_le_gowers
#check AstraMean.loss_le
#print axioms AstraMean.law_cs
#print axioms AstraMean.mixed_le_gowers
#print axioms AstraMean.loss_le
