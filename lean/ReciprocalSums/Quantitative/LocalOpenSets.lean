import ReciprocalSums.Quantitative.CongruenceClasses
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Shrinking arbitrary nonempty p-adic opens in Theorem 6.1

Choose closed balls around natural residue representatives, of positive
precision, contained in the original opens. The valuations are constant
on these entire p-adic balls in the
ambient product of p-adic integer rings.
-/
open ReciprocalSums.CrossPrime Filter Topology
namespace ReciprocalSums.Quantitative
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure OpenSixData (K : ℤ) where
  lower : 32 ≤ K
  four_dvd : 4 ∣ K
  u₀ : ℚ
  u₁ : ℚ
  v₀ : ℚ
  v₁ : ℚ
  widths : u₀ < u₁ ∧ v₀ < v₁
  closure : ∀ x y : ℝ, (u₀:ℝ) ≤ x → x ≤ (u₁:ℝ) → (v₀:ℝ) ≤ y → y ≤ (v₁:ℝ) →
    ∀ j, 0 < V (four K 1) x y j
  S : Finset ℕ
  primes : ∀ p ∈ S, Nat.Prime p
  small : 2 ∈ S ∧ 3 ∈ S ∧ 5 ∈ S
  U : ∀ p : ℕ, ∀ [Fact p.Prime], Set (ℤ_[p] × ℤ_[p])
  valid : ∀ (p : ℕ) [Fact p.Prime], p ∈ S →
    IsOpen (U p) ∧ (U p).Nonempty ∧
    ∀ z ∈ U p, IsUnit z.2 ∧ ∀ j, V (four K 1) z.1 z.2 j ≠ 0

namespace OpenSixData
variable {K : ℤ} (D : OpenSixData K)
variable {p : ℕ} [Fact p.Prime]

private lemma stable {z : ℤ_[p] × ℤ_[p]}
    (f : ℤ_[p] × ℤ_[p] → ℤ_[p]) (hc : Continuous f) (hn : f z ≠ 0) :
    ∀ᶠ w in 𝓝 z, ‖f w‖ = ‖f z‖ := by
  have ht : Tendsto f (𝓝 z) (𝓝 (f z)) := hc.continuousAt
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (f z) (norm_pos_iff.mpr hn))] with w hw
  rw [dist_eq_norm] at hw
  have he := PadicInt.norm_eq_of_norm_add_lt_right (z1:=f w) (z2:=-f z)
    (by rw [norm_neg, ← sub_eq_add_neg]; exact hw)
  rwa [norm_neg] at he

private lemma stable_all (F : Forms 4) (z : ℤ_[p] × ℤ_[p])
    (hn : ∀ j, V F z.1 z.2 j ≠ 0) :
    ∀ᶠ w : ℤ_[p] × ℤ_[p] in 𝓝 z, ∀ j, ‖V F w.1 w.2 j‖ = ‖V F z.1 z.2 j‖ := by
  apply eventually_all.mpr
  intro j
  exact stable (fun w => V F w.1 w.2 j) (by cases j <;> simp only [V] <;> fun_prop) (hn j)

private lemma subball {P : ℤ_[p] × ℤ_[p] → Prop} {z : ℤ_[p] × ℤ_[p]}
    (h : ∀ᶠ w in 𝓝 z, P w) :
    ∃ a b d : ℕ, ∀ w : ℤ_[p] × ℤ_[p],
      dist w (a,b) ≤ (p : ℝ)^(-((d+1:ℕ) : ℤ)) → P w := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha⟩ := PadicInt.denseRange_natCast.exists_dist_lt z.1 (half_pos hε)
  obtain ⟨b,hb⟩ := PadicInt.denseRange_natCast.exists_dist_lt z.2 (half_pos hε)
  obtain ⟨d,hd⟩ := PadicInt.exists_pow_neg_lt p (half_pos hε)
  have hx : dist ((a,b) : ℤ_[p] × ℤ_[p]) z < ε / 2 := by
    rw [dist_comm, Prod.dist_eq]
    exact max_lt ha hb
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hd' : (p:ℝ)^(-((d+1:ℕ) : ℤ)) < ε/2 :=
    lt_of_le_of_lt (zpow_le_zpow_right₀ hp (by omega)) hd
  refine ⟨a,b,d,?_⟩
  intro w hw
  apply he
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith [lt_of_le_of_lt hw hd'])

private structure Slice where
  a : ℕ
  b : ℕ
  d : ℕ
  e : Slot 4 → ℕ

private def Fits (D : OpenSixData K) (p : ℕ) [Fact p.Prime] (s : Slice) : Prop :=
  ∀ w : ℤ_[p] × ℤ_[p], dist w (s.a,s.b) ≤ (p : ℝ)^(-((s.d+1:ℕ) : ℤ)) →
    w ∈ D.U p ∧ ∀ j (n : ℕ), ‖V (four K 1) w.1 w.2 j‖ ≤ (p:ℝ)^(-(n:ℤ)) ↔ (n:ℕ) ≤ s.e j

private lemma choose_slice (p : ℕ) [Fact p.Prime] (hp : p ∈ D.S) :
    ∃ s, D.Fits p s := by
  obtain ⟨hu,⟨z,hz⟩,h⟩ := D.valid p hp
  have ha := (h z hz).2
  have he : ∀ᶠ w in 𝓝 z, w ∈ D.U p := hu.mem_nhds hz
  obtain ⟨a,b,d,hs⟩ := subball (he.and (stable_all (four K 1) z ha))
  refine ⟨⟨a,b,d,fun j => (V (four K 1) z.1 z.2 j).valuation⟩,?_⟩
  intro w hw
  obtain ⟨hm,hv⟩ := hs w hw
  refine ⟨hm, fun j n => ?_⟩
  rw [hv]
  exact PadicInt.norm_le_pow_iff_le_valuation _ (ha j) n

private noncomputable def row (p : ℕ) : Slice :=
  if hp : p ∈ D.S then
    let _ : Fact p.Prime := ⟨D.primes p hp⟩
    Classical.choose (D.choose_slice p hp)
  else ⟨0,0,0,fun _ => 0⟩

private noncomputable def chosen : Cosets 4 :=
  ⟨four K 1,D.u₀,D.u₁,D.v₀,D.v₁,D.S,D.primes,
    fun p => (D.row p).d, fun p => (D.row p).a, fun p => (D.row p).b,fun p => (D.row p).e⟩

/-- The selected p-adic balls lie in the prescribed open sets, and
the norm tests specify the exact valuations throughout each ball. -/
structure Selected (C : Cosets 4) : Prop where
  forms : C.forms = four K 1
  box : C.u₀ = D.u₀ ∧ C.u₁ = D.u₁ ∧ C.v₀ = D.v₀ ∧ C.v₁ = D.v₁
  support : C.S = D.S
  ball : ∀ (p : ℕ) [Fact p.Prime], p ∈ D.S → ∀ w : ℤ_[p] × ℤ_[p],
    dist w (C.rx p,C.ry p) ≤ (p:ℝ)^(-((C.depth p+1:ℕ) : ℤ)) →
      w ∈ D.U p ∧ ∀ j (n : ℕ), ‖V C.forms w.1 w.2 j‖ ≤ (p:ℝ)^(-(n:ℤ)) ↔ n ≤ C.powers p j

theorem select : ∃ C, D.Selected C := by
  refine ⟨D.chosen, rfl, ⟨rfl,rfl,rfl,rfl⟩, rfl, ?_⟩
  intro p inst hp
  change D.Fits p (D.row p)
  rw [row, dite_eq_left hp]
  exact Classical.choose_spec (D.choose_slice p hp)

def Count : Prop := ∃ C : Cosets 4, D.Selected C ∧ C.Count

private theorem close_cast {x : ℤ} {a d : ℕ} (h : x ≡ a [ZMOD (p^(d+1):ℕ)]) :
    dist (x:ℤ_[p]) (a:ℤ_[p]) ≤ (p:ℝ)^(-((d+1:ℕ):ℤ)) := by
  have hd := Int.modEq_iff_dvd.mp h.symm
  rw [Nat.cast_pow] at hd
  rw [dist_eq_norm]
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (PadicInt.norm_int_le_pow_iff_dvd (p:=p) (n:=d+1)).mpr hd

variable {D} {C : Cosets 4}

theorem Selected.integer (h : D.Selected C) (hp : p ∈ D.S)
    {x y : ℤ} (hs : C.Stays p x y) :
    ((x:ℤ_[p]),(y:ℤ_[p])) ∈ D.U p ∧
      (¬ (p:ℤ) ∣ y) ∧ ∀ j, ExactAt p (C.powers p j) (V C.forms x y j) := by
  have hd : dist ((x:ℤ_[p]),(y:ℤ_[p])) (C.rx p,C.ry p) ≤
      (p:ℝ)^(-((C.depth p+1:ℕ):ℤ)) := by
    rw [Prod.dist_eq]
    exact max_le (close_cast hs.1) (close_cast hs.2)
  obtain ⟨hu,hv⟩ := h.ball p hp _ hd
  refine ⟨hu,?_,?_⟩
  · have hy : ‖(y:ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp ((D.valid p hp).2.2 _ hu).1
    exact fun hy' => (PadicInt.norm_int_lt_one_iff_dvd (p:=p) y |>.mpr hy').ne hy
  · intro j
    have eval : ((V C.forms x y j:ℤ) : ℤ_[p]) = V C.forms (x:ℤ_[p]) y j := by
      cases j <;> simp [V]
    have hdiv (n : ℕ) : (p:ℤ)^n ∣ V C.forms x y j ↔ n ≤ C.powers p j := by
      rw [← PadicInt.norm_int_le_pow_iff_dvd, eval]
      exact hv j n
    exact ⟨(hdiv _).mpr le_rfl,fun he => (Nat.not_succ_le_self _) ((hdiv _).mp he)⟩

theorem Selected.count (h : D.Selected C) (g : General) : C.Count := by
  have local_data (p : ℕ) (hp : p ∈ C.S) (x y : ℤ) (hs : C.Stays p x y) :
      (¬ (p:ℤ) ∣ y) ∧ ∀ j, ExactAt p (C.powers p j) (V C.forms x y j) := by
    let _ : Fact p.Prime := ⟨C.primes p hp⟩
    exact (h.integer (h.support ▸ hp) hs).2
  apply theorem_6_1_cosets_of_general g K C D.lower D.four_dvd h.forms
    (by rw [h.support]; exact D.small) _ (fun p hp x y hs => (local_data p hp x y hs).1)
  obtain ⟨a,b,c,d⟩ := h.box
  refine ⟨by rw [a,b,c,d]; exact D.widths, ?_, fun p hp x y hs => (local_data p hp x y hs).2⟩
  rw [a,b,c,d,h.forms]
  exact D.closure

end OpenSixData

theorem theorem_6_1_open_of_general (g : General) {K : ℤ} (D : OpenSixData K) : D.Count := by
  obtain ⟨C,h⟩ := D.select
  exact ⟨C,h,h.count g⟩

end ReciprocalSums.Quantitative
