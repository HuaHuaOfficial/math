import Conjectures.Erdos.ProgressionsPort.G0006
import Conjectures.Erdos.ProgressionsPort.G0007
import Conjectures.Erdos.ProgressionsPort.G0008
import Conjectures.Erdos.ProgressionsPort.G0009
import Conjectures.Erdos.ProgressionsPort.G0010

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.GridNormalizationDenominator
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_integer_scaled_grid_matrix {ι κ : Type*}
    (H : Matrix ι κ ℝ) (l : ℕ) (hgrid : ∀ j, H.col j ∈ realDenominatorGrid l) :
    ∃ Z : Matrix ι κ ℤ, Z.map (Int.castRingHom ℝ) = (l : ℝ) • H := by
  choose z hz using hgrid
  refine ⟨fun i j => z j i, ?_⟩
  ext i j
  exact congrFun (hz j) i

theorem scaled_integer_minor_eq {ι : Type*} {k : ℕ}
    (Z : Matrix ι (Fin k) ℤ) (H : Matrix ι (Fin k) ℝ) (t : ℝ)
    (hZ : Z.map (Int.castRingHom ℝ) = t • H) (p : Fin k → ι) :
    ((Z.submatrix p id).det : ℝ) = t ^ k * (H.submatrix p id).det := by
  calc
    _ = ((Z.submatrix p id).map (Int.castRingHom ℝ)).det :=
      (Int.castRingHom ℝ).map_det _
    _ = (t • H.submatrix p id).det := by
      congr 1
      ext i j
      exact congrArg (fun M : Matrix ι (Fin k) ℝ => M (p i) j) hZ
    _ = _ := by rw [Matrix.det_smul, Fintype.card_fin]

theorem scaled_integer_minor_natAbs_bound {ι : Type*} {k : ℕ}
    (Z : Matrix ι (Fin k) ℤ) (H : Matrix ι (Fin k) ℝ) (t C : ℝ) (ht : 0 < t)
    (hZ : Z.map (Int.castRingHom ℝ) = t • H)
    (hminor : ∀ p : Fin k → ι, |(H.submatrix p id).det| ≤ C) :
    ∀ p : Fin k → ι, (Z.submatrix p id).det.natAbs ≤ Nat.ceil (C * t ^ k) := by
  intro p
  have h : |((Z.submatrix p id).det : ℝ)| ≤ C * t ^ k := by
    rw [scaled_integer_minor_eq Z H t hZ, abs_mul, abs_of_pos (pow_pos ht _)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hminor p) (pow_pos ht k).le
  have hc := h.trans (Nat.le_ceil (C * t ^ k))
  apply (Nat.cast_le (α := ℝ)).mp
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hc

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem exists_bounded_rational_grid_matrix {ι κ : Type*}
    (A : Matrix ι κ ℝ) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ j, A.col j ∈ realDenominatorGrid l)
    (C : ℝ) (hbound : ∀ i j, |A i j| ≤ C) :
    ∃ Q : Matrix ι κ ℚ, Q.map (Rat.castHom ℝ) = A ∧
      ∀ i j, RationalHeightLE (Q i j) (max l (Nat.ceil ((l : ℝ) * C))) := by
  obtain ⟨Z, hZ⟩ := exists_integer_scaled_grid_matrix A l hgrid
  let Q : Matrix ι κ ℚ := fun i j => (Z i j : ℚ) / l
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨Q, ?_, ?_⟩
  · ext i j
    change (((Z i j : ℚ) / l : ℚ) : ℝ) = A i j
    push_cast
    apply (div_eq_iff hlr.ne').mpr
    have h := congrArg (fun B : Matrix ι κ ℝ => B i j) hZ
    change (Z i j : ℝ) = (l : ℝ) * A i j at h
    simpa only [mul_comm] using h
  · intro i j
    have hz : (Z i j).natAbs ≤ Nat.ceil ((l : ℝ) * C) := by
      have he : (Z i j : ℝ) = (l : ℝ) * A i j :=
        congrArg (fun B : Matrix ι κ ℝ => B i j) hZ
      have hb : |(Z i j : ℝ)| ≤ (l : ℝ) * C := by
        rw [he, abs_mul, abs_of_pos hlr]
        exact mul_le_mul_of_nonneg_left (hbound i j) hlr.le
      have hc := hb.trans (Nat.le_ceil ((l : ℝ) * C))
      apply (Nat.cast_le (α := ℝ)).mp
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
    change RationalHeightLE ((Z i j : ℚ) / l) _
    have h := rationalHeightLE_fraction (Z i j) (l : ℤ)
      (by exact_mod_cast hl.ne') (hz.trans (le_max_right _ _))
      (by simpa only [Int.natAbs_natCast] using le_max_left l (Nat.ceil ((l : ℝ) * C)))
    simpa only [Int.cast_natCast] using h

theorem exists_bounded_rational_map_matrix {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ j, f (Pi.single j 1) ∈ realDenominatorGrid l)
    (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    ∃ Q : Matrix ι κ ℚ,
      (∀ i j, RationalHeightLE (Q i j) (max l (Nat.ceil ((l : ℝ) * C)))) ∧
      ∀ x, f x = Q.map (Rat.castHom ℝ) *ᵥ x := by
  have hcol (j : κ) : (LinearMap.toMatrix' f).col j = f (Pi.single j 1) := by
    funext i
    exact LinearMap.toMatrix'_apply f i j
  obtain ⟨Q, hQ, hheight⟩ := exists_bounded_rational_grid_matrix (LinearMap.toMatrix' f) l hl
    (fun j => by rw [hcol]; exact hgrid j) C (by
      intro i j
      rw [LinearMap.toMatrix'_apply]
      have h := (norm_le_pi_norm (f (Pi.single j 1)) i).trans (hbound (Pi.single j 1))
      simpa only [Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] using h)
  refine ⟨Q, hheight, fun x => ?_⟩
  rw [hQ]
  exact (LinearMap.toMatrix'_mulVec f x).symm

end Erdos3

end

section

namespace Erdos3

theorem scaled_integer_row_normalization_cast {ι : Type*} {k : ℕ}
    (Z : Matrix ι (Fin k) ℤ) (H : Matrix ι (Fin k) ℝ) (t : ℝ) (ht : t ≠ 0)
    (hZ : Z.map (Int.castRingHom ℝ) = t • H)
    (p : Fin k → ι) (hp : (H.submatrix p id).det ≠ 0)
    (hZp : (Z.submatrix p id).det ≠ 0) :
    let W := Z.map (Int.castRingHom ℚ)
    (W * (W.submatrix p id)⁻¹).map (Rat.castHom ℝ) = H * (H.submatrix p id)⁻¹ := by
  dsimp only
  ext i j
  have he := integer_row_normalization_entry Z p hZp i j
  change (((Z.map (Int.castRingHom ℚ) *
    ((Z.map (Int.castRingHom ℚ)).submatrix p id)⁻¹) i j : ℚ) : ℝ) = _
  rw [he]
  simp only [Rat.cast_div, Rat.cast_intCast]
  rw [scaled_integer_minor_eq Z H t hZ, scaled_integer_minor_eq Z H t hZ]
  rw [row_normalization_entry H p hp i j]
  field_simp

theorem exists_bounded_rational_row_normalization {ι : Type*} {k : ℕ}
    (H : Matrix ι (Fin k) ℝ) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ j, H.col j ∈ realDenominatorGrid l)
    (p : Fin k → ι) (hp : (H.submatrix p id).det ≠ 0)
    (C : ℝ) (hminor : ∀ q : Fin k → ι, |(H.submatrix q id).det| ≤ C) :
    ∃ Q : Matrix ι (Fin k) ℚ,
      Q.map (Rat.castHom ℝ) = H * (H.submatrix p id)⁻¹ ∧
      (∀ i j, RationalHeightLE (Q i j) (Nat.ceil (C * (l : ℝ) ^ k))) ∧
      Q.submatrix p id = 1 := by
  obtain ⟨Z, hZ⟩ := exists_integer_scaled_grid_matrix H l hgrid
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hZp : (Z.submatrix p id).det ≠ 0 := by
    intro hz
    have hf := scaled_integer_minor_eq Z H (l : ℝ) hZ p
    rw [hz, Int.cast_zero] at hf
    exact (mul_ne_zero (pow_ne_zero _ hlr.ne') hp) hf.symm
  let W := Z.map (Int.castRingHom ℚ)
  let Q := W * (W.submatrix p id)⁻¹
  have hWp : (W.submatrix p id).det ≠ 0 := by
    have he : (W.submatrix p id).det = ((Z.submatrix p id).det : ℚ) := by
      change ((Z.submatrix p id).map (Int.castRingHom ℚ)).det = _
      exact ((Int.castRingHom ℚ).map_det _).symm
    rw [he]
    exact_mod_cast hZp
  refine ⟨Q, ?_, ?_, row_normalization_submatrix W p hWp⟩
  · exact scaled_integer_row_normalization_cast Z H (l : ℝ) hlr.ne' hZ p hp hZp
  · intro i j
    exact integer_row_normalization_height Z p hZp _
      (scaled_integer_minor_natAbs_bound Z H (l : ℝ) C hlr hZ hminor) i j

end Erdos3

end

section

namespace Erdos3

theorem integer_row_normalization_grid {ι : Type*} {k : ℕ}
    (Z : Matrix ι (Fin k) ℤ) (p : Fin k → ι) (hp : (Z.submatrix p id).det ≠ 0) :
    let W := Z.map (Int.castRingHom ℚ)
    ∀ j, (W * (W.submatrix p id)⁻¹).col j ∈
      denominatorGrid (Z.submatrix p id).det.natAbs := by
  let d := (Z.submatrix p id).det
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hp
  have habs : (d.natAbs : ℚ) = (d.sign : ℚ) * (d : ℚ) := by
    calc
      _ = ((d.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = ((d.sign * d : ℤ) : ℚ) :=
        congrArg (fun z : ℤ => (z : ℚ)) (Int.sign_mul_self_eq_natAbs d).symm
      _ = _ := Int.cast_mul _ _
  dsimp only
  intro j
  refine ⟨fun i => d.sign * (Z.submatrix (Function.update p j i) id).det, fun i => ?_⟩
  change (d.natAbs : ℚ) *
    ((Z.map (Int.castRingHom ℚ) * ((Z.map (Int.castRingHom ℚ)).submatrix p id)⁻¹) i j) = _
  rw [integer_row_normalization_entry Z p hp i j]
  change (d.natAbs : ℚ) * (_ / (d : ℚ)) = _
  rw [habs, Int.cast_mul]
  field_simp

theorem exists_grid_row_normalization {ι : Type*} {k : ℕ}
    (B : Matrix ι (Fin k) ℝ) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ j, B.col j ∈ realDenominatorGrid l)
    (p : Fin k → ι) (hp : (B.submatrix p id).det ≠ 0)
    (C : ℝ) (hminor : |(B.submatrix p id).det| ≤ C) :
    ∃ D : ℕ, 0 < D ∧ D ≤ Nat.ceil (C * (l : ℝ) ^ k) ∧
      ∃ Q : Matrix ι (Fin k) ℚ,
        (∀ j, Q.col j ∈ denominatorGrid D) ∧
        Q.map (Rat.castHom ℝ) = B * (B.submatrix p id)⁻¹ ∧
        Q.submatrix p id = 1 := by
  obtain ⟨Z, hZ⟩ := exists_integer_scaled_grid_matrix B l hgrid
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hZp : (Z.submatrix p id).det ≠ 0 := by
    intro hz
    have hf := scaled_integer_minor_eq Z B (l : ℝ) hZ p
    rw [hz, Int.cast_zero] at hf
    exact (mul_ne_zero (pow_ne_zero _ hlr.ne') hp) hf.symm
  have hbound : (Z.submatrix p id).det.natAbs ≤ Nat.ceil (C * (l : ℝ) ^ k) := by
    have h : |((Z.submatrix p id).det : ℝ)| ≤ C * (l : ℝ) ^ k := by
      rw [scaled_integer_minor_eq Z B (l : ℝ) hZ, abs_mul,
        abs_of_pos (pow_pos hlr _)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hminor (pow_pos hlr k).le
    have hc := h.trans (Nat.le_ceil (C * (l : ℝ) ^ k))
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
  let W := Z.map (Int.castRingHom ℚ)
  have hWp : (W.submatrix p id).det ≠ 0 := by
    have he : (W.submatrix p id).det = ((Z.submatrix p id).det : ℚ) := by
      change ((Z.submatrix p id).map (Int.castRingHom ℚ)).det = _
      exact ((Int.castRingHom ℚ).map_det _).symm
    rw [he]
    exact_mod_cast hZp
  refine ⟨_, Int.natAbs_pos.mpr hZp, hbound, W * (W.submatrix p id)⁻¹,
    integer_row_normalization_grid Z p hZp, ?_, row_normalization_submatrix W p hWp⟩
  exact scaled_integer_row_normalization_cast Z B (l : ℝ) hlr.ne' hZ p hp hZp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PartiallyBoundedNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_partially_bounded_grid_normalization {ι κ : Type*} {k : ℕ}
    (B : Matrix ι (Fin k) ℝ) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ j, B.col j ∈ realDenominatorGrid l)
    (e : κ → ι) (p : Fin k → κ)
    (hp : (B.submatrix (e ∘ p) id).det ≠ 0)
    (C : ℝ) (hminor : ∀ q : Fin k → κ, |(B.submatrix (e ∘ q) id).det| ≤ C) :
    ∃ D : ℕ, 0 < D ∧ D ≤ Nat.ceil (C * (l : ℝ) ^ k) ∧
      ∃ Q : Matrix ι (Fin k) ℚ,
        (∀ j, Q.col j ∈ denominatorGrid D) ∧
        Q.map (Rat.castHom ℝ) = B * (B.submatrix (e ∘ p) id)⁻¹ ∧
        Q.submatrix (e ∘ p) id = 1 ∧
        (∀ i j, RationalHeightLE (Q (e i) j) (Nat.ceil (C * (l : ℝ) ^ k))) := by
  obtain ⟨D, hD, hDle, Q, hQgrid, hQ, hQid⟩ :=
    exists_grid_row_normalization B l hl hgrid (e ∘ p) hp C (hminor p)
  let H := B.submatrix e id
  have hHgrid (j) : H.col j ∈ realDenominatorGrid l := by
    obtain ⟨z, hz⟩ := hgrid j
    refine ⟨fun i => z (e i), ?_⟩
    funext i
    exact congrFun hz (e i)
  obtain ⟨QH, hQH, hheight, _⟩ :=
    exists_bounded_rational_row_normalization H l hl hHgrid p hp C hminor
  have heq : Q.submatrix e id = QH := by
    ext i j
    apply Rat.cast_injective (α := ℝ)
    change (Q (e i) j : ℝ) = (QH i j : ℝ)
    calc
      _ = (B * (B.submatrix (e ∘ p) id)⁻¹) (e i) j :=
        congrArg (fun M : Matrix ι (Fin k) ℝ => M (e i) j) hQ
      _ = (H * (H.submatrix p id)⁻¹) i j := rfl
      _ = _ := (congrArg (fun M : Matrix κ (Fin k) ℝ => M i j) hQH).symm
  refine ⟨D, hD, hDle, Q, hQgrid, hQ, hQid, ?_⟩
  intro i j
  have h := congrArg (fun M : Matrix κ (Fin k) ℚ => M i j) heq
  change Q (e i) j = QH i j at h
  rw [h]
  exact hheight i j

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalClearedMatrixReal
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem matrixDenominator_mul_entry_real (S : Matrix ι κ ℚ) (i : ι) (j : κ) :
    (matrixDenominator S : ℝ) * (S i j : ℝ) = (clearedMatrix S i j : ℝ) := by
  classical
  have h : (clearedMatrix S i j : ℚ) = (matrixDenominator S : ℚ) * S i j :=
    congrFun (congrFun (clearedMatrix_cast S) i) j
  exact_mod_cast h.symm

theorem matrixDenominator_mul_entry_real_integral (S : Matrix ι κ ℚ) (i : ι) (j : κ) :
    ∃ z : ℤ, (matrixDenominator S : ℝ) * (S i j : ℝ) = (z : ℝ) :=
  ⟨clearedMatrix S i j, matrixDenominator_mul_entry_real S i j⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedCorrelationPairs
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_supported_correlation_pairs {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq X]
    (A : Finset X) (hA : A.Nonempty) (S : I → Finset X) (hSA : ∀ i, S i ⊆ A)
    (B : X → ℂ) (v : I → X → ℂ) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hB : ∀ x ∈ A, ‖B x‖ ≤ 1) (hv : ∀ i x, x ∈ S i → ‖v i x‖ ≤ 1)
    (hsize : ∀ i, α ≤ (S i).card / (A.card : ℝ))
    (hcorr : ∀ i, δ ≤ ‖𝔼 x ∈ S i, B x * v i x‖) :
    ∃ P : Finset (I × I), P.Nonempty ∧
      (α * δ) ^ 2 / 2 * (Fintype.card I : ℝ) ^ 2 ≤ (P.card : ℝ) ∧
      ∀ t ∈ P, (S t.1 ∩ S t.2).Nonempty ∧
        (α * δ) ^ 2 / 2 ≤ ‖𝔼 x ∈ S t.1 ∩ S t.2, v t.1 x * star (v t.2 x)‖ ∧
        (α * δ) ^ 2 / 2 ≤ (S t.1 ∩ S t.2).card / (A.card : ℝ) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hA
  have hA : A.Nonempty := ⟨x₀, hx₀⟩
  let : Nonempty A := ⟨⟨x₀, hx₀⟩⟩
  let u (i : I) (x : A) := zeroExtendFinset (S i) (v i) x.val
  have huc (i : I) : α * δ ≤ ‖𝔼 x : A, B x.val * u i x‖ := by
    have heq : ‖𝔼 x : A, B x.val * u i x‖ =
        ((S i).card / (A.card : ℝ)) * ‖𝔼 x ∈ S i, B x * v i x‖ := by
      change ‖𝔼 x : A, B x.val * zeroExtendFinset (S i) (v i) x.val‖ = _
      rw [expect_finset_subtype A (fun x => B x * zeroExtendFinset (S i) (v i) x)]
      simp_rw [zeroExtendFinset_mul_left]
      exact norm_expect_zeroExtendFinset A (S i) (hSA i) _
    rw [heq]
    exact mul_le_mul (hsize i) (hcorr i) hδ.le (by positivity)
  obtain ⟨P, hP, hPsize, hPcor⟩ := exists_dense_correlation_pairs
    (fun x : A => B x.val) u (mul_pos hα hδ) (fun x => hB x.val x.property)
    (fun i x => zeroExtendFinset_norm_le_one (S i) (v i) (hv i) x.val) huc
  refine ⟨P, hP, hPsize, ?_⟩
  intro t ht
  have hJA : S t.1 ∩ S t.2 ⊆ A := Finset.Subset.trans Finset.inter_subset_left (hSA t.1)
  have heq : ‖𝔼 x : A, u t.1 x * star (u t.2 x)‖ =
      ((S t.1 ∩ S t.2).card / (A.card : ℝ)) *
        ‖𝔼 x ∈ S t.1 ∩ S t.2, v t.1 x * star (v t.2 x)‖ := by
    change ‖𝔼 x : A, zeroExtendFinset (S t.1) (v t.1) x.val *
      star (zeroExtendFinset (S t.2) (v t.2) x.val)‖ = _
    rw [expect_finset_subtype A (fun x => zeroExtendFinset (S t.1) (v t.1) x *
      star (zeroExtendFinset (S t.2) (v t.2) x))]
    simp_rw [zeroExtendFinset_mul_star]
    exact norm_expect_zeroExtendFinset A (S t.1 ∩ S t.2) hJA _
  have hp := hPcor t ht
  rw [heq] at hp
  have hpos : 0 < (α * δ) ^ 2 / 2 := by positivity
  have hJ : (S t.1 ∩ S t.2).Nonempty := by
    by_contra hempty
    have he : S t.1 ∩ S t.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    simp only [he, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul] at hp
    exact (not_le_of_gt hpos) hp
  have hnorm : ‖𝔼 x ∈ S t.1 ∩ S t.2, v t.1 x * star (v t.2 x)‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply (Finset.expect_le_expect _).trans_eq (Finset.expect_const hJ 1)
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv t.1 x hx₁)).trans (hv t.2 x hx₂)
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hratio : ((S t.1 ∩ S t.2).card / (A.card : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ hApos).mpr
    simpa only [one_mul] using (Nat.cast_le.mpr (Finset.card_le_card hJA) :
      ((S t.1 ∩ S t.2).card : ℝ) ≤ A.card)
  refine ⟨hJ, ?_, ?_⟩
  · exact hp.trans ((mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans_eq (one_mul _))
  · exact hp.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (mul_one _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.TupleResidueConditioning
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def tupleColumnMatrix {I J : Type*} {Ω : J → Type*}
    (c : ∀ j, Ω j → I → ℤ) (x : ∀ j, Ω j) : Matrix I J ℤ :=
  Matrix.of (fun i j => c j (x j) i)

noncomputable def columnResidueSet {I X : Type*} [Fintype X]
    (c : X → I → ℤ) (m : ℕ) (r : I → ZMod m) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => integerResidueMap I m (c x) = r)

theorem mem_columnResidueSet {I X : Type*} [Fintype X]
    (c : X → I → ℤ) (m : ℕ) (r : I → ZMod m) (x : X) :
    x ∈ columnResidueSet c m r ↔ integerResidueMap I m (c x) = r := by
  classical
  simp only [columnResidueSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem tupleColumnMatrix_residue_iff {I J : Type*} {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (c : ∀ j, Ω j → I → ℤ) (m : ℕ) (r : Matrix I J (ZMod m)) (x : ∀ j, Ω j) :
    integerResidueMatrix (tupleColumnMatrix c x) m = r ↔
      ∀ j, x j ∈ columnResidueSet (c j) m (fun i => r i j) := by
  simp only [mem_columnResidueSet]
  constructor
  · intro h j
    funext i
    exact congrFun (congrFun h i) j
  · intro h
    ext i j
    exact congrFun (h j) i

theorem tupleColumnMatrix_residue_set {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
    (c : ∀ j, Ω j → I → ℤ) (m : ℕ) (r : Matrix I J (ZMod m)) :
    Finset.univ.filter (fun x => integerResidueMatrix (tupleColumnMatrix c x) m = r) =
      FiniteProbabilityWeights.piRestrictionSet (fun j => columnResidueSet (c j) m (fun i => r i j)) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    FiniteProbabilityWeights.mem_piRestrictionSet, tupleColumnMatrix_residue_iff]

theorem tupleColumnMatrix_residue_mass {I J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (c : ∀ j, Ω j → I → ℤ)
    (m : ℕ) (r : Matrix I J (ZMod m)) :
    (FiniteProbabilityWeights.pi p).mass
      (FiniteProbabilityWeights.piRestrictionSet (fun j => columnResidueSet (c j) m (fun i => r i j))) =
      ∏ j, (p j).mass (columnResidueSet (c j) m (fun i => r i j)) :=
  FiniteProbabilityWeights.piRestriction_mass _ _

theorem tupleColumnMatrix_residue_condition {I J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (c : ∀ j, Ω j → I → ℤ)
    (m : ℕ) (r : Matrix I J (ZMod m))
    (hr : ∀ j, 0 < (p j).mass (columnResidueSet (c j) m (fun i => r i j))) :
    FiniteProbabilityWeights.pi
      (fun j => (p j).condition (columnResidueSet (c j) m (fun i => r i j)) (hr j)) =
    (FiniteProbabilityWeights.pi p).condition
      (FiniteProbabilityWeights.piRestrictionSet (fun j => columnResidueSet (c j) m (fun i => r i j)))
      (FiniteProbabilityWeights.piRestriction_mass_pos p _ hr) :=
  FiniteProbabilityWeights.pi_condition _ _ _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem condition_weight_support {X : Type*} [Fintype X] [DecidableEq X]
    (p : FiniteProbabilityWeights X) (G : Finset X) (hG : 0 < p.mass G)
    (x : X) (hx : (p.condition G hG).weight x ≠ 0) : x ∈ G ∧ p.weight x ≠ 0 := by
  have hm : x ∈ G := by
    by_contra hn
    exact hx (by simp [FiniteProbabilityWeights.condition, hn])
  refine ⟨hm, ?_⟩
  intro hz
  exact hx (by simp [FiniteProbabilityWeights.condition, hz])

theorem piRestriction_positive_factors {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (G : ∀ j, Finset (Ω j))
    (h : 0 < (FiniteProbabilityWeights.pi p).mass (FiniteProbabilityWeights.piRestrictionSet G)) :
    ∀ j, 0 < (p j).mass (G j) := by
  intro j
  by_contra hn
  have hz : (p j).mass (G j) = 0 := le_antisymm (le_of_not_gt hn) ((p j).mass_nonneg _)
  have hzero : (∏ j, (p j).mass (G j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
  rw [FiniteProbabilityWeights.piRestriction_mass, hzero] at h
  exact (lt_irrefl 0) h

theorem tupleResidue_condition_independent {I J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (c : ∀ j, Ω j → I → ℤ)
    (m : ℕ) (r : Matrix I J (ZMod m))
    (h : 0 < (FiniteProbabilityWeights.pi p).mass
      (FiniteProbabilityWeights.piRestrictionSet (fun j => columnResidueSet (c j) m (fun i => r i j)))) :
    let hr := piRestriction_positive_factors p (fun j => columnResidueSet (c j) m (fun i => r i j)) h
    (FiniteProbabilityWeights.pi p).condition
        (FiniteProbabilityWeights.piRestrictionSet (fun j => columnResidueSet (c j) m (fun i => r i j))) h =
      FiniteProbabilityWeights.pi
        (fun j => (p j).condition (columnResidueSet (c j) m (fun i => r i j)) (hr j)) := by
  exact (FiniteProbabilityWeights.pi_condition _ _ _).symm

theorem tupleResidue_condition_support {I J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (c : ∀ j, Ω j → I → ℤ)
    (m : ℕ) (r : Matrix I J (ZMod m))
    (h : 0 < (FiniteProbabilityWeights.pi p).mass
      (FiniteProbabilityWeights.piRestrictionSet (fun j => columnResidueSet (c j) m (fun i => r i j))))
    (x : ∀ j, Ω j)
    (hx : ((FiniteProbabilityWeights.pi p).condition
      (FiniteProbabilityWeights.piRestrictionSet (fun j => columnResidueSet (c j) m (fun i => r i j))) h).weight x ≠ 0) :
    integerResidueMatrix (tupleColumnMatrix c x) m = r := by
  apply (tupleColumnMatrix_residue_iff c m r x).mpr
  exact (FiniteProbabilityWeights.mem_piRestrictionSet _ x).mp
    (condition_weight_support _ _ h x hx).1

theorem spatialResiduePattern_card (I N : Type*) [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N] (m : ℕ) [NeZero m] :
    Fintype.card (Matrix (Unit ⊕ I) N (ZMod m)) = m ^ ((Fintype.card I + 1) * Fintype.card N) := by
  rw [← Fintype.card_congr (Matrix.of : ((Unit ⊕ I) → N → ZMod m) ≃ Matrix (Unit ⊕ I) N (ZMod m))]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_unit]
  rw [← pow_mul]
  congr 1
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.LocalWeightedSampling
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem correlation_eq_sum_add (L : Finset G) (f g : G → ℝ) (a b : G) :
    correlation L f g (a - b) = (∑ x, f (x + a) * g (x + b)) / L.card := by
  rw [correlation_sub]
  congr 1
  apply Fintype.sum_equiv (Equiv.neg G)
  intro x
  simp [sub_eq_add_neg, add_comm]

theorem correlation_nonneg (L : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (t : G) :
    0 ≤ correlation L f g t :=
  div_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hf _) (hg _))) (by positivity)

theorem expect_local_sample_pair (L U : Finset G) (hL : L.Nonempty) (hU : U.Nonempty)
    (f : G → ℝ) (a b : G) {M : ℝ} (hM : 0 < M)
    (hsupport : ∀ x, x ∉ U → f (x + a) * f (x + b) = 0) :
    (𝔼 x : U, (f ((x : G) + a) / M) * (f ((x : G) + b) / M)) =
      ((L.card : ℝ) / ((U.card : ℝ) * M ^ 2)) * correlation L f f (a - b) := by
  have hLc : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_ne_zero
  have hUc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_ne_zero
  have hsum : (∑ x ∈ U, f (x + a) * f (x + b)) = ∑ x, f (x + a) * f (x + b) := by
    apply Finset.sum_subset (Finset.subset_univ U)
    intro x _ hx
    exact hsupport x hx
  rw [Fintype.expect_eq_sum_div_card,
    Finset.sum_coe_sort U (fun x : G => (f (x + a) / M) * (f (x + b) / M)), Fintype.card_coe]
  simp_rw [div_mul_div_comm, ← pow_two]
  rw [← Finset.sum_div, hsum, correlation_eq_sum_add]
  field_simp

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalWeightedSifting
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_subset_sum_ge_weighted {ι : Type*} (S : Finset ι)
    (u f : ι → ℝ) (hu : ∀ a ∈ S, 0 ≤ u a ∧ u a ≤ 1) :
    ∃ A ⊆ S, (∑ a ∈ S, u a * f a) ≤ ∑ a ∈ A, f a := by
  classical
  refine ⟨S.filter (fun a => 0 ≤ f a), Finset.filter_subset _ _, ?_⟩
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hf : 0 ≤ f a
  · simpa only [hf, ite_true, one_mul] using mul_le_mul_of_nonneg_right (hu a ha).2 hf
  · simp only [hf, ite_false]
    exact mul_nonpos_of_nonneg_of_nonpos (hu a ha).1 (le_of_not_ge hf)

theorem exists_rectangle_sum_ge_weighted {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (w : ι → κ → ℝ)
    (hu : ∀ a ∈ S, 0 ≤ u a ∧ u a ≤ 1)
    (hv : ∀ b ∈ T, 0 ≤ v b ∧ v b ≤ 1) :
    ∃ A ⊆ S, ∃ B ⊆ T,
      (∑ a ∈ S, ∑ b ∈ T, u a * v b * w a b) ≤ ∑ a ∈ A, ∑ b ∈ B, w a b := by
  obtain ⟨A, hAS, hA⟩ := exists_subset_sum_ge_weighted S u
    (fun a => ∑ b ∈ T, v b * w a b) hu
  obtain ⟨B, hBT, hB⟩ := exists_subset_sum_ge_weighted T v
    (fun b => ∑ a ∈ A, w a b) hv
  refine ⟨A, hAS, B, hBT, ?_⟩
  calc
    _ = ∑ a ∈ S, u a * ∑ b ∈ T, v b * w a b := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ a ∈ A, ∑ b ∈ T, v b * w a b := hA
    _ = ∑ b ∈ T, v b * ∑ a ∈ A, w a b := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ b ∈ B, ∑ a ∈ A, w a b := hB
    _ = _ := Finset.sum_comm

end Erdos3

end

section

namespace Erdos3.WeightedSifting

open scoped BigOperators

variable {Ω ι κ : Type*}

noncomputable def sampleWeight (P : Ω → ι → ℝ) {q : ℕ} (t : Fin q → Ω) (a : ι) : ℝ :=
  ∏ i, P (t i) a

theorem sampleWeight_bounds (P : Ω → ι → ℝ) {q : ℕ} (t : Fin q → Ω) (a : ι)
    (hP : ∀ x, 0 ≤ P x a ∧ P x a ≤ 1) :
    0 ≤ sampleWeight P t a ∧ sampleWeight P t a ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i _ => (hP (t i)).1)
  · exact Finset.prod_le_one₀ (fun i _ => (hP (t i)).1) (fun i _ => (hP (t i)).2)

variable [Fintype Ω]

theorem expect_sampleWeight_mul (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ)
    (q : ℕ) (a : ι) (b : κ) :
    (𝔼 t : Fin q → Ω, sampleWeight P t a * sampleWeight Q t b) =
      (𝔼 x : Ω, P x a * Q x b) ^ q := by
  simpa only [sampleWeight, ← Finset.prod_mul_distrib, Fintype.piFinset_univ] using
    (Finset.expect_pow Finset.univ (fun x => P x a * Q x b) q).symm

theorem expect_sample_score (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ)
    (q : ℕ) (S : Finset ι) (T : Finset κ) (w : ι → κ → ℝ) :
    (𝔼 t : Fin q → Ω, ∑ a ∈ S, ∑ b ∈ T,
      sampleWeight P t a * sampleWeight Q t b * w a b) =
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q * w a b := by
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.expect_mul, expect_sampleWeight_mul]

theorem exists_rectangle_score_ge [Nonempty Ω]
    (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ) (q : ℕ)
    (S : Finset ι) (T : Finset κ) (w : ι → κ → ℝ)
    (hP : ∀ x, ∀ a ∈ S, 0 ≤ P x a ∧ P x a ≤ 1)
    (hQ : ∀ x, ∀ b ∈ T, 0 ≤ Q x b ∧ Q x b ≤ 1) :
    ∃ A ⊆ S, ∃ B ⊆ T,
      (∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q * w a b) ≤
        ∑ a ∈ A, ∑ b ∈ B, w a b := by
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_le_expect
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin q → Ω)).Nonempty)
    (le_of_eq (expect_sample_score P Q q S T w).symm)
  obtain ⟨A, hAS, B, hBT, hAB⟩ := exists_rectangle_sum_ge_weighted S T
    (sampleWeight P t) (sampleWeight Q t) w
    (fun a ha => sampleWeight_bounds P t a (fun x => hP x a ha))
    (fun b hb => sampleWeight_bounds Q t b (fun x => hQ x b hb))
  exact ⟨A, hAS, B, hBT, ht.trans hAB⟩

end Erdos3.WeightedSifting

end

section

namespace Erdos3.WeightedSifting

open scoped BigOperators

variable {Ω ι κ : Type*} [Fintype Ω] [Nonempty Ω]

theorem exists_dense_rectangle_of_score
    (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ) (q : ℕ)
    (S : Finset ι) (T : Finset κ) (hS : S.Nonempty) (hT : T.Nonempty)
    (bad : ι → κ → Bool)
    (hP : ∀ x, ∀ a ∈ S, 0 ≤ P x a ∧ P x a ≤ 1)
    (hQ : ∀ x, ∀ b ∈ T, 0 ≤ Q x b ∧ Q x b ≤ 1)
    {delta epsilon : ℝ} (hdelta : 0 < delta) (hepsilon : 0 < epsilon)
    (hscore : delta * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q *
        (1 - (if bad a b then 1 else 0) / epsilon)) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      delta * (S.card : ℝ) ≤ A.card ∧ delta * (T.card : ℝ) ≤ B.card ∧
      (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) ≤
        epsilon * (A.card : ℝ) * B.card := by
  obtain ⟨A, hAS, B, hBT, hAB⟩ := exists_rectangle_score_ge P Q q S T
    (fun a b => 1 - (if bad a b then 1 else 0) / epsilon) hP hQ
  have hsum : (∑ a ∈ A, ∑ b ∈ B, (1 - (if bad a b then (1 : ℝ) else 0) / epsilon)) =
      (A.card : ℝ) * B.card -
        (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) / epsilon := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_div]
  have hscoreAB := hscore.trans hAB
  rw [hsum] at hscoreAB
  have hbad0 : 0 ≤ ∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0 := by positivity
  have hprod : delta * (S.card : ℝ) * T.card ≤ (A.card : ℝ) * B.card := by
    linarith [div_nonneg hbad0 hepsilon.le]
  obtain ⟨hA, hB, hAdensity, hBdensity⟩ := rectangle_density_bounds hAS hBT hS hT hdelta hprod
  refine ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, ?_⟩
  have hdiv : (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) / epsilon ≤
      (A.card : ℝ) * B.card := by
    have : 0 ≤ delta * (S.card : ℝ) * T.card := by positivity
    linarith
  have h := (div_le_iff₀ hepsilon).mp hdiv
  nlinarith

theorem exists_dense_rectangle_of_moments
    (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ) (q : ℕ)
    (S : Finset ι) (T : Finset κ) (hS : S.Nonempty) (hT : T.Nonempty)
    (bad : ι → κ → Bool)
    (hP : ∀ x, ∀ a ∈ S, 0 ≤ P x a ∧ P x a ≤ 1)
    (hQ : ∀ x, ∀ b ∈ T, 0 ≤ Q x b ∧ Q x b ≤ 1)
    {mu epsilon : ℝ} (hmu : 0 < mu) (hepsilon : 0 < epsilon)
    (htotal : mu * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q)
    (hbad : (∑ a ∈ S, ∑ b ∈ T,
      if bad a b then (𝔼 x : Ω, P x a * Q x b) ^ q else 0) ≤
        epsilon / 2 * mu * (S.card : ℝ) * T.card) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      mu / 2 * (S.card : ℝ) ≤ A.card ∧ mu / 2 * (T.card : ℝ) ≤ B.card ∧
      (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) ≤
        epsilon * (A.card : ℝ) * B.card := by
  apply exists_dense_rectangle_of_score P Q q S T hS hT bad hP hQ (by positivity) hepsilon
  have hpoint (a : ι) (b : κ) :
      (𝔼 x : Ω, P x a * Q x b) ^ q * (1 - (if bad a b then 1 else 0) / epsilon) =
        (𝔼 x : Ω, P x a * Q x b) ^ q -
          (if bad a b then (𝔼 x : Ω, P x a * Q x b) ^ q else 0) / epsilon := by
    split_ifs <;> ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hbad' : (∑ a ∈ S, ∑ b ∈ T,
      if bad a b then (𝔼 x : Ω, P x a * Q x b) ^ q else 0) / epsilon ≤
        mu / 2 * (S.card : ℝ) * T.card := by
    apply (div_le_iff₀ hepsilon).mpr
    nlinarith [hbad]
  linarith

end Erdos3.WeightedSifting

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exists_dense_sets_of_correlation_moment
    (L U S T K : Finset G) (hL : L.Nonempty) (hU : U.Nonempty)
    (hS : S.Nonempty) (hT : T.Nonempty) (f : G → ℝ)
    {M alpha threshold epsilon : ℝ} (hM : 0 < M) (halpha : 0 < alpha)
    (hthreshold : 0 ≤ threshold) (hepsilon : 0 < epsilon)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hsupport : ∀ a ∈ S, ∀ b ∈ T, ∀ x, x ∉ U → f (x + a) * f (x + b) = 0)
    (q : ℕ)
    (hmoment : alpha ^ q ≤ 𝔼 a ∈ S, 𝔼 b ∈ T, correlation L f f (a - b) ^ q)
    (hbad : ∀ a ∈ S, ∀ b ∈ T, a - b ∉ K → correlation L f f (a - b) ≤ threshold)
    (hseparation : threshold ^ q ≤ epsilon / 2 * alpha ^ q) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      (((L.card : ℝ) / ((U.card : ℝ) * M ^ 2) * alpha) ^ q / 2) * S.card ≤ A.card ∧
      (((L.card : ℝ) / ((U.card : ℝ) * M ^ 2) * alpha) ^ q / 2) * T.card ≤ B.card ∧
      1 - epsilon ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, if a - b ∈ K then (1 : ℝ) else 0 := by
  classical
  let : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  let P : U → G → ℝ := fun x a => f ((x : G) + a) / M
  let beta : ℝ := (L.card : ℝ) / ((U.card : ℝ) * M ^ 2)
  let bad : G → G → Bool := fun a b => decide (a - b ∉ K)
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hbeta : 0 < beta := by dsimp [beta]; positivity
  have hP (x : U) (a : G) : 0 ≤ P x a ∧ P x a ≤ 1 := by
    exact ⟨div_nonneg (hf _).1 hM.le, (div_le_one hM).mpr (hf _).2⟩
  have hkernel (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ T) :
      (𝔼 x : U, P x a * P x b) = beta * correlation L f f (a - b) :=
    expect_local_sample_pair L U hL hU f a b hM (hsupport a ha b hb)
  have hsumcorr : alpha ^ q * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, correlation L f f (a - b) ^ q := by
    simp_rw [Finset.expect_eq_sum_div_card] at hmoment
    rw [← Finset.sum_div, div_div] at hmoment
    have h := (le_div_iff₀ (mul_pos hTc hSc)).mp hmoment
    nlinarith
  have hraw : (∑ a ∈ S, ∑ b ∈ T, (𝔼 x : U, P x a * P x b) ^ q) =
      beta ^ q * ∑ a ∈ S, ∑ b ∈ T, correlation L f f (a - b) ^ q := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hkernel a ha b hb, mul_pow]
  have htotal : (beta * alpha) ^ q * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : U, P x a * P x b) ^ q := by
    rw [hraw]
    calc
      _ = beta ^ q * (alpha ^ q * (S.card : ℝ) * T.card) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumcorr (pow_nonneg hbeta.le q)
  have hbadmoment : (∑ a ∈ S, ∑ b ∈ T,
      if bad a b then (𝔼 x : U, P x a * P x b) ^ q else 0) ≤
        epsilon / 2 * (beta * alpha) ^ q * (S.card : ℝ) * T.card := by
    calc
      _ ≤ ∑ _a ∈ S, ∑ _b ∈ T, (beta * threshold) ^ q := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        by_cases h : bad a b
        · simp only [h, ite_true]
          have hnot : a - b ∉ K := by simpa [bad] using h
          rw [hkernel a ha b hb]
          exact pow_le_pow_left₀
            (mul_nonneg hbeta.le (correlation_nonneg L f f (fun x => (hf x).1) (fun x => (hf x).1) _))
            (mul_le_mul_of_nonneg_left (hbad a ha b hb hnot) hbeta.le) q
        · simp only [h]
          exact pow_nonneg (mul_nonneg hbeta.le hthreshold) q
      _ = beta ^ q * threshold ^ q * (S.card : ℝ) * T.card := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_pow]
        ring
      _ ≤ beta ^ q * (epsilon / 2 * alpha ^ q) * (S.card : ℝ) * T.card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hseparation (pow_nonneg hbeta.le q)) hSc.le) hTc.le
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, hbadAB⟩ :=
    WeightedSifting.exists_dense_rectangle_of_moments P P q S T hS hT bad
      (fun x a _ => hP x a) (fun x b _ => hP x b)
      (pow_pos (mul_pos hbeta halpha) q) hepsilon htotal hbadmoment
  refine ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, ?_⟩
  have hprob := good_pair_expect_ge A B hA hB bad hbadAB
  simpa [bad] using hprob

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedRudin
noncomputable section
namespace OAI

section

noncomputable section

open _root_.Finset Function Real
open scoped BigOperators ComplexConjugate NNReal

namespace Erdos3.RelativeChangSanders

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem IsWeightedDissociated.mono_K {mu : G → ℝ} {K L : ℝ}
    {Delta : Finset (AddChar G ℂ)}
    (h : IsWeightedDissociated mu K Delta) (hKL : K ≤ L) :
    IsWeightedDissociated mu L Delta := by
  intro u hu
  exact (h u hu).trans (Real.exp_le_exp.mpr hKL)

theorem IsWeightedDissociated.mono_subset {mu : G → ℝ} {K : ℝ}
    {Delta Gamma : Finset (AddChar G ℂ)}
    (h : IsWeightedDissociated mu K Delta) (hsub : Gamma ⊆ Delta) :
    IsWeightedDissociated mu K Gamma := by
  intro u hu
  let v : AddChar G ℂ → ℂ := fun psi ↦ if psi ∈ Gamma then u psi else 0
  have hv : ∀ psi ∈ Delta, ‖v psi‖ ≤ 1 := by
    intro psi hpsi
    by_cases hp : psi ∈ Gamma
    · simpa [v, hp] using hu psi hp
    · simp [v, hp]
  have heq (x : G) :
      ∏ psi ∈ Delta, (1 + (v psi * psi x).re) =
        ∏ psi ∈ Gamma, (1 + (u psi * psi x).re) := by
    rw [← Finset.prod_subset hsub]
    · apply prod_congr rfl
      intro psi hpsi
      simp [v, hpsi]
    · intro psi hpsiDelta hpsiGamma
      simp [v, hpsiGamma]
  simpa only [heq] using h v hv

omit [AddCommGroup G] in

theorem exp_weightedAverage_le_weightedAverage_exp
    (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : G, w x = 1)
    (f : G → ℝ) :
    exp (∑ x : G, w x * f x) ≤ ∑ x : G, w x * exp (f x) := by
  have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset G))
    (p := f) (fun x _ ↦ hw x) (by simpa using hw_sum)
    (fun x _ ↦ Set.mem_univ (f x))
  simpa using h

theorem weighted_rudin_exp_ineq
    (mu : G → ℝ) (K : ℝ) (Delta : Finset (AddChar G ℂ))
    (hmu : ∀ x, 0 ≤ mu x)
    (hDelta : IsWeightedDissociated mu K Delta)
    (c : AddChar G ℂ → ℂ) :
    ∑ x : G, mu x * exp ((∑ psi ∈ Delta, c psi * psi x).re) ≤
      exp (K + (∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) := by
  have hexp (z : ℂ) :
      exp z.re ≤ cosh ‖z‖ + (z / ‖z‖).re * sinh ‖z‖ := by
    calc
      _ = exp ((z / ‖z‖).re * ‖z‖) := by
        obtain rfl | hz := eq_or_ne z 0 <;> simp [*]
      _ ≤ _ := exp_mul_le_cosh_add_mul_sinh
        (by simpa using z.abs_re_div_norm_le_one) _
  choose u hu huc using fun psi ↦ Complex.exists_norm_mul_eq_self (c psi)
  have hu0 (psi : AddChar G ℂ) : u psi ≠ 0 := fun h ↦ by
    simpa [h] using hu psi
  have hpoint (x : G) :
      exp ((∑ psi ∈ Delta, c psi * psi x).re) ≤
        ∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re) := by
    calc
      exp ((∑ psi ∈ Delta, c psi * psi x).re) =
          ∏ psi ∈ Delta, exp ((c psi * psi x).re) := by
            simp_rw [← exp_sum, ← Complex.re_sum]
      _ ≤ ∏ psi ∈ Delta,
          (cosh ‖c psi * psi x‖ +
            ((c psi * psi x) / ‖c psi * psi x‖).re *
              sinh ‖c psi * psi x‖) := by
        gcongr with psi hpsi
        exact hexp _
      _ = ∏ psi ∈ Delta,
          (cosh ‖c psi‖ +
            (u psi * (c psi * psi x) / (u psi * ↑‖c psi‖)).re *
              sinh ‖c psi‖) := by
        apply prod_congr rfl
        intro psi hpsi
        rw [norm_mul, AddChar.norm_apply, mul_one,
          mul_div_mul_left _ _ (hu0 psi)]
      _ = ∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re) := by
        apply prod_congr rfl
        intro psi hpsi
        obtain hc | hc := eq_or_ne (c psi) 0
        · simp [hc]
        simp only [huc, mul_left_comm (u psi), mul_div_cancel_left₀ _ hc,
          ← Complex.re_mul_ofReal, mul_right_comm]
  let q : AddChar G ℂ → ℝ := fun psi ↦ sinh ‖c psi‖ / cosh ‖c psi‖
  let v : AddChar G ℂ → ℂ := fun psi ↦ (q psi : ℂ) * u psi
  have hfactor (x : G) :
      (∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re)) =
        (∏ psi ∈ Delta, cosh ‖c psi‖) *
          (∏ psi ∈ Delta,
            (1 + (v psi * psi x).re)) := by
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro psi hpsi
    have hcosh : cosh ‖c psi‖ ≠ 0 := ne_of_gt (cosh_pos _)
    have hsinh_re :
        (u psi * (sinh ‖c psi‖ : ℂ) * psi x).re =
          sinh ‖c psi‖ * (u psi * psi x).re := by
      rw [show u psi * (sinh ‖c psi‖ : ℂ) * psi x =
          (sinh ‖c psi‖ : ℂ) * (u psi * psi x) by ring]
      exact Complex.re_ofReal_mul _ _
    have hv_re : (v psi * psi x).re = q psi * (u psi * psi x).re := by
      rw [show v psi * psi x = (q psi : ℂ) * (u psi * psi x) by
        simp [v]; ring]
      exact Complex.re_ofReal_mul _ _
    rw [hsinh_re, hv_re]
    dsimp [q]
    field_simp
  calc
    ∑ x : G, mu x * exp ((∑ psi ∈ Delta, c psi * psi x).re) ≤
        ∑ x : G, mu x * ∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re) := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (hpoint x) (hmu x)
    _ = (∏ psi ∈ Delta, cosh ‖c psi‖) *
        (∑ x : G, mu x *
          ∏ psi ∈ Delta,
            (1 + (v psi * psi x).re)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [hfactor]
      ring
    _ ≤ (∏ psi ∈ Delta, cosh ‖c psi‖) * exp K := by
      gcongr
      apply hDelta v
      intro psi hpsi
      have hq : |q psi| ≤ 1 := by
        simpa [q, Real.tanh_eq_sinh_div_cosh] using (Real.abs_tanh_lt_one ‖c psi‖).le
      simpa [v, norm_mul, hu psi, Complex.norm_real, Real.norm_eq_abs] using hq
    _ ≤ exp ((∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) * exp K := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      calc
        ∏ psi ∈ Delta, cosh ‖c psi‖ ≤
            ∏ psi ∈ Delta, exp (‖c psi‖ ^ 2 / 2) := by
          gcongr with psi hpsi
          exact cosh_le_exp_half_sq _
        _ = exp ((∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) := by
          simp_rw [← exp_sum, ← sum_div]
    _ = exp (K + (∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) := by
      rw [← exp_add]
      congr 1
      ring

end Erdos3.RelativeChangSanders

end

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalCorrelationBounds
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem correlation_self_le_sq (L : Finset G) (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) {M : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (t : G) : correlation L f f t ≤ M ^ 2 := by
  have hM : 0 ≤ M := (hf 0).1.trans (hf 0).2
  have hcard : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  unfold correlation
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ x : G, if x ∈ L then M ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ L
      · simp only [hx, ite_true]
        simpa only [pow_two] using mul_le_mul (hf (x + t)).2 (hf x).2 (hf x).1 hM
      · simp [hx, hsupport x hx]
    _ = _ := by simp [mul_comm]

theorem abs_correlation_self_pow_le (L : Finset G) (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) {M : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (t : G) (q : ℕ) :
    |correlation L f f t ^ q| ≤ M ^ (2 * q) := by
  have hcorr := correlation_nonneg L f f (fun x => (hf x).1) (fun x => (hf x).1) t
  rw [abs_of_nonneg (pow_nonneg hcorr q), pow_mul]
  exact pow_le_pow_left₀ hcorr (correlation_self_le_sq L hL f hsupport hf t) q

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalCorrelationEnergy
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem correlation_self_le_zero (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L f f t ≤ correlation L f f 0 := by
  have hshift : (∑ x, f (x + t) ^ 2) = ∑ x, f x ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  have hsum : (∑ x, f (x + t) * f x) ≤ ∑ x, f x ^ 2 := by
    have h : (∑ x, 2 * (f (x + t) * f x)) ≤ ∑ x, (f (x + t) ^ 2 + f x ^ 2) :=
      Finset.sum_le_sum (fun x _ => by nlinarith [sq_nonneg (f (x + t) - f x)])
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift] at h
    linarith
  have h := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg L.card : (0 : ℝ) ≤ L.card)
  simpa only [correlation, add_zero, pow_two] using h

theorem correlation_average (L C : Finset G) (f : G → ℝ) (t : G) :
    correlation L (fun x => 𝔼 c ∈ C, f (x + c)) (fun x => 𝔼 c ∈ C, f (x + c)) t =
      𝔼 c ∈ C, 𝔼 d ∈ C, correlation L f f (t + c - d) := by
  change ((∑ x, (𝔼 c ∈ C, f ((x + t) + c)) * (𝔼 d ∈ C, f (x + d))) / L.card) = _
  simp_rw [Finset.expect_mul_expect, ← Finset.expect_sum_comm, Finset.expect_div]
  apply Finset.expect_congr rfl
  intro c _
  apply Finset.expect_congr rfl
  intro d _
  rw [correlation_eq_sum_add]
  simp only [add_assoc]

theorem opposite_average_correlation_le_square_mean (L C : Finset G) (f : G → ℝ) (t : G) :
    (𝔼 c ∈ C, 𝔼 d ∈ C, correlation L f f (t + c - d)) ≤
      (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.card := by
  rw [← correlation_average]
  have h := correlation_self_le_zero L (fun x => 𝔼 c ∈ C, f (x + c)) t
  simpa only [correlation, add_zero, pow_two] using h

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RelativeSpectrumDimension
noncomputable section
namespace OAI

section

open Finset
open scoped BigOperators

namespace Erdos3

noncomputable def realFinsetIndicator {G : Type*} (A : Finset G) (x : G) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

namespace RelativeSpectrumBridge

variable {G : Type*} [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in

theorem sum_realFinsetIndicator_mul_eq_const_mul_card
    {B X : Finset G} (hXB : X ⊆ B) {w : G → ℝ} {c : ℝ}
    (hw : ∀ x ∈ B, w x = c) :
    ∑ x : G, realFinsetIndicator X x * w x = c * X.card := by
  classical
  calc
    ∑ x : G, realFinsetIndicator X x * w x = ∑ x ∈ X, c := by
      rw [← Finset.sum_subset (s₁ := X) (s₂ := Finset.univ)]
      · apply Finset.sum_congr rfl
        intro x hx
        simp [realFinsetIndicator, hx, hw x (hXB hx)]
      · simp
      · intro x hxU hxX
        simp [realFinsetIndicator, hxX]
    _ = c * X.card := by simp [mul_comm]

theorem sum_realFinsetIndicator_mul_character_eq_const_mul
    {B X : Finset G} (hXB : X ⊆ B) {w : G → ℝ} {c : ℝ}
    (hw : ∀ x ∈ B, w x = c) (psi : AddChar G ℂ) :
    ∑ x : G, ((realFinsetIndicator X x * w x : ℝ) : ℂ) * psi x =
      (c : ℂ) * Chang.spectrumSum X psi := by
  classical
  calc
    ∑ x : G, ((realFinsetIndicator X x * w x : ℝ) : ℂ) * psi x =
        ∑ x ∈ X, (c : ℂ) * psi x := by
      rw [← Finset.sum_subset (s₁ := X) (s₂ := Finset.univ)]
      · apply Finset.sum_congr rfl
        intro x hx
        simp [realFinsetIndicator, hx, hw x (hXB hx)]
      · simp
      · intro x hxU hxX
        simp [realFinsetIndicator, hxX]
    _ = (c : ℂ) * Chang.spectrumSum X psi := by
      rw [Chang.spectrumSum, Finset.mul_sum]

theorem mem_relativeLargeSpectrum_of_eq_const_iff
    {B X : Finset G} (hXB : X ⊆ B) {w : G → ℝ} {c : ℝ}
    (hw : ∀ x ∈ B, w x = c) (hc : 0 < c)
    (eta : ℝ) (psi : AddChar G ℂ) :
    psi ∈ RelativeChangSanders.relativeLargeSpectrum w (realFinsetIndicator X) eta ↔
      psi ∈ Chang.largeSpectrum X eta := by
  classical
  rw [RelativeChangSanders.mem_relativeLargeSpectrum, Chang.mem_largeSpectrum]
  rw [sum_realFinsetIndicator_mul_eq_const_mul_card hXB hw]
  rw [sum_realFinsetIndicator_mul_character_eq_const_mul hXB hw]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  constructor
  · intro h
    have hh : c * (eta * (X.card : ℝ)) ≤
        c * ‖Chang.spectrumSum X psi‖ := by
      calc
        c * (eta * (X.card : ℝ)) = eta * (c * (X.card : ℝ)) := by ring
        _ ≤ c * ‖Chang.spectrumSum X psi‖ := h
    nlinarith
  · intro h
    calc
      eta * (c * (X.card : ℝ)) = c * (eta * (X.card : ℝ)) := by ring
      _ ≤ c * ‖Chang.spectrumSum X psi‖ :=
        mul_le_mul_of_nonneg_left h hc.le

end RelativeSpectrumBridge
end Erdos3

end

section

noncomputable section

open _root_.Finset Function Real
open scoped BigOperators ComplexConjugate NNReal

namespace Erdos3.RelativeChangSanders

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem card_weightedDissociated_relativeLargeSpectrum_le
    (mu f : G → ℝ) (K eta : ℝ) (Delta : Finset (AddChar G ℂ))
    (hmu : ∀ x, 0 ≤ mu x) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (heta : 0 < eta)
    (hDelta : IsWeightedDissociated mu K Delta)
    (hsub : Delta ⊆ relativeLargeSpectrum mu f eta)
    (hmass : 0 < ∑ x : G, f x * mu x) :
    (Delta.card : ℝ) ≤
      2 * (K + log ((∑ x : G, f x * mu x)⁻¹)) / eta ^ 2 := by
  let a : ℝ := ∑ x : G, f x * mu x
  have ha : 0 < a := by simpa [a] using hmass
  let spec : AddChar G ℂ → ℂ := fun psi ↦
    ∑ x : G, (f x * mu x : ℝ) * psi x
  choose u hu huspec using fun psi : AddChar G ℂ ↦
    Complex.exists_norm_eq_mul_self (spec psi)
  let c : AddChar G ℂ → ℂ := fun psi ↦ (eta : ℂ) * u psi
  let P : G → ℝ := fun x ↦ (∑ psi ∈ Delta, c psi * psi x).re
  have hc_norm (psi : AddChar G ℂ) : ‖c psi‖ ^ 2 = eta ^ 2 := by
    simp [c, hu, abs_of_pos heta]
  have hc_sq : ∑ psi ∈ Delta, ‖c psi‖ ^ 2 = eta ^ 2 * Delta.card := by
    simp_rw [hc_norm]
    simp
    ring
  have hcomplex :
      ∑ x : G, ((f x * mu x : ℝ) : ℂ) *
          (∑ psi ∈ Delta, c psi * psi x) =
        (eta : ℂ) * ∑ psi ∈ Delta, (‖spec psi‖ : ℂ) := by
    calc
      ∑ x : G, ((f x * mu x : ℝ) : ℂ) *
          (∑ psi ∈ Delta, c psi * psi x) =
          ∑ psi ∈ Delta,
            c psi * ∑ x : G, ((f x * mu x : ℝ) : ℂ) * psi x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro psi hpsi
        apply sum_congr rfl
        intro x hx
        ring
      _ = ∑ psi ∈ Delta, (eta : ℂ) * (‖spec psi‖ : ℂ) := by
        apply sum_congr rfl
        intro psi hpsi
        dsimp [c, spec]
        rw [mul_assoc, ← huspec]
      _ = (eta : ℂ) * ∑ psi ∈ Delta, (‖spec psi‖ : ℂ) := by
        rw [Finset.mul_sum]
  have hmeanP :
      ∑ x : G, f x * mu x * P x =
        eta * ∑ psi ∈ Delta, ‖spec psi‖ := by
    have hre := congrArg Complex.re hcomplex
    calc
      ∑ x : G, f x * mu x * P x =
          (∑ x : G, ((f x * mu x : ℝ) : ℂ) *
            (∑ psi ∈ Delta, c psi * psi x)).re := by
        simp [P, Complex.re_sum, Complex.mul_re]
      _ = ((eta : ℂ) *
          ∑ psi ∈ Delta, (‖spec psi‖ : ℂ)).re := hre
      _ = eta * ∑ psi ∈ Delta, ‖spec psi‖ := by simp
  have hmean_lower :
      eta ^ 2 * a * Delta.card ≤ ∑ x : G, f x * mu x * P x := by
    rw [hmeanP]
    calc
      eta ^ 2 * a * (Delta.card : ℝ) =
          ∑ psi ∈ Delta, eta * (eta * a) := by
        simp
        ring
      _ ≤ ∑ psi ∈ Delta, eta * ‖spec psi‖ := by
        gcongr with psi hpsi
        have hs := mem_relativeLargeSpectrum.mp (hsub hpsi)
        simpa [a, spec] using hs
      _ = eta * ∑ psi ∈ Delta, ‖spec psi‖ := by
        rw [Finset.mul_sum]
  let w : G → ℝ := fun x ↦ f x * mu x / a
  have hw0 : ∀ x, 0 ≤ w x := by
    intro x
    exact div_nonneg (mul_nonneg (hf0 x) (hmu x)) ha.le
  have hw_sum : ∑ x : G, w x = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    dsimp [a]
    exact div_self ha.ne'
  have hmean_w : eta ^ 2 * Delta.card ≤ ∑ x : G, w x * P x := by
    calc
      eta ^ 2 * (Delta.card : ℝ) ≤
          (∑ x : G, f x * mu x * P x) / a := by
        rw [le_div_iff₀ ha]
        calc
          eta ^ 2 * (Delta.card : ℝ) * a =
              eta ^ 2 * a * (Delta.card : ℝ) := by ring
          _ ≤ _ := hmean_lower
      _ = ∑ x : G, w x * P x := by
        dsimp [w]
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro x hx
        ring
  have hJensen :
      exp (eta ^ 2 * Delta.card) ≤
        ∑ x : G, w x * exp (P x) := by
    calc
      exp (eta ^ 2 * Delta.card) ≤ exp (∑ x : G, w x * P x) := by
        exact Real.exp_le_exp.mpr hmean_w
      _ ≤ _ := exp_weightedAverage_le_weightedAverage_exp w hw0 hw_sum P
  have hweighted_le :
      ∑ x : G, w x * exp (P x) ≤
        a⁻¹ * ∑ x : G, mu x * exp (P x) := by
    dsimp [w]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x hx
    rw [div_eq_inv_mul]
    calc
      a⁻¹ * (f x * mu x) * exp (P x) ≤
          a⁻¹ * (1 * mu x) * exp (P x) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
        exact mul_le_mul_of_nonneg_right (hf1 x) (hmu x)
      _ = a⁻¹ * (mu x * exp (P x)) := by ring
  have hRudin :
      ∑ x : G, mu x * exp (P x) ≤
        exp (K + eta ^ 2 * Delta.card / 2) := by
    have hr := weighted_rudin_exp_ineq mu K Delta hmu hDelta c
    simpa [P, hc_sq] using hr
  have hchain :
      exp (eta ^ 2 * Delta.card) ≤
        a⁻¹ * exp (K + eta ^ 2 * Delta.card / 2) :=
    hJensen.trans (hweighted_le.trans
      (mul_le_mul_of_nonneg_left hRudin (inv_nonneg.mpr ha.le)))
  have hmul :
      a * exp (eta ^ 2 * Delta.card) ≤
        exp (K + eta ^ 2 * Delta.card / 2) := by
    calc
      a * exp (eta ^ 2 * Delta.card) ≤
          a * (a⁻¹ * exp (K + eta ^ 2 * Delta.card / 2)) := by
        gcongr
      _ = exp (K + eta ^ 2 * Delta.card / 2) := by
        field_simp
  have hlinear :
      log a + eta ^ 2 * Delta.card ≤
        K + eta ^ 2 * Delta.card / 2 := by
    rw [← exp_log ha, ← exp_add] at hmul
    exact Real.exp_le_exp.mp hmul
  have heta_sq : 0 < eta ^ 2 := sq_pos_of_pos heta
  rw [le_div_iff₀ heta_sq]
  rw [log_inv]
  nlinarith

theorem card_weightedDissociated_realFinsetIndicator_le
    (B X : Finset G) (hXB : X ⊆ B) (hX : X.Nonempty)
    (w : G → ℝ) (c R eta : ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x ∈ B, w x = c)
    (hc : 0 < c) (hR : (c * X.card)⁻¹ ≤ R)
    (heta : 0 < eta) (Delta : Finset (AddChar G ℂ))
    (hDelta : IsWeightedDissociated w 1 Delta)
    (hsub : Delta ⊆ Chang.largeSpectrum X eta) :
    (Delta.card : ℝ) ≤ 2 * (1 + log R) / eta ^ 2 := by
  classical
  have hmass_eq :
      ∑ x : G, realFinsetIndicator X x * w x = c * X.card :=
    RelativeSpectrumBridge.sum_realFinsetIndicator_mul_eq_const_mul_card hXB hw
  have hmass : 0 < ∑ x : G, realFinsetIndicator X x * w x := by
    rw [hmass_eq]
    have hXcard : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    positivity
  have hsub' : Delta ⊆
      relativeLargeSpectrum w (realFinsetIndicator X) eta := by
    intro psi hpsi
    exact (RelativeSpectrumBridge.mem_relativeLargeSpectrum_of_eq_const_iff
      hXB hw hc eta psi).2 (hsub hpsi)
  have hdim := card_weightedDissociated_relativeLargeSpectrum_le
    w (realFinsetIndicator X) 1 eta Delta hw0
    (by intro x; unfold realFinsetIndicator; split <;> norm_num)
    (by intro x; unfold realFinsetIndicator; split <;> norm_num)
    heta hDelta hsub' hmass
  have hmassInv :
      ((∑ x : G, realFinsetIndicator X x * w x)⁻¹) ≤ R := by
    simpa [hmass_eq] using hR
  have hlog :
      log ((∑ x : G, realFinsetIndicator X x * w x)⁻¹) ≤ log R :=
    Real.log_le_log (inv_pos.mpr hmass) hmassInv
  calc
    (Delta.card : ℝ) ≤
        2 * (1 + log ((∑ x : G, realFinsetIndicator X x * w x)⁻¹)) /
          eta ^ 2 := by simpa using hdim
    _ ≤ 2 * (1 + log R) / eta ^ 2 := by
      gcongr

end Erdos3.RelativeChangSanders

end

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalMomentScale
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem abs_sum_mul_sub_le {ι : Type*} [Fintype ι] (u v f : ι → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    |(∑ x, u x * f x) - ∑ x, v x * f x| ≤ M * ∑ x, |u x - v x| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |u x * f x - v x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |u x - v x| * |f x| := by simp only [← sub_mul, abs_mul]
    _ ≤ ∑ x, |u x - v x| * M :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _))
    _ = M * ∑ x, |u x - v x| := by rw [← Finset.sum_mul]; ring

namespace LocalConvolution

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem correlation_swap (L : Finset G) (f g : G → ℝ) (t : G) :
    correlation L f g t = correlation L g f (-t) := by
  unfold correlation
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro x
  simp [mul_comm]

theorem correlation_sub_self (L : Finset G) (f g : G → ℝ) (t : G) :
    correlation L (fun x => f x - g x) (fun x => f x - g x) t =
      correlation L f f t - correlation L f g t - correlation L g f t + correlation L g g t := by
  unfold correlation
  simp_rw [sub_mul, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

variable [DecidableEq G]

omit [AddCommGroup G] [Fintype G] in
theorem indicator_div_card (L : Finset G) (x : G) :
    realFinsetIndicator L x / (L.card : ℝ) = realUniformMass L x := by
  by_cases hx : x ∈ L <;> simp [realFinsetIndicator, realUniformMass, hx, one_div]

omit [AddCommGroup G] in
theorem sum_uniformMass_mul_eq_one {L : Finset G} (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card) :
    ∑ x, realUniformMass L x * f x = 1 := by
  have hcard : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
  have hpoint (x : G) : realUniformMass L x * f x = f x / L.card := by
    by_cases hx : x ∈ L
    · simp [realUniformMass, hx, div_eq_mul_inv, mul_comm]
    · simp [realUniformMass, hx, hsupport x hx]
  simp_rw [hpoint]
  rw [← Finset.sum_div, hsum, div_self hcard]

theorem correlation_indicator_left_eq (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L (realFinsetIndicator L) f t = ∑ x, realUniformMass L (x + t) * f x := by
  rw [correlation, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← div_mul_eq_mul_div, indicator_div_card]

theorem correlation_indicator_right_eq (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L f (realFinsetIndicator L) t = ∑ x, realUniformMass L (x - t) * f x := by
  rw [correlation_swap, correlation_indicator_left_eq]
  simp only [sub_eq_add_neg]

theorem convolution_indicator_eq (L : Finset G)
    (hsymm : ∀ x, -x ∈ L ↔ x ∈ L) (f : G → ℝ) (t : G) :
    convolution L (realFinsetIndicator L) f t = ∑ x, realUniformMass L (x - t) * f x := by
  rw [convolution, Finset.sum_div]
  apply Fintype.sum_equiv (Equiv.subLeft t)
  intro x
  have hindex : (t - x) - t = -x := by abel
  have hneg : realUniformMass L (-x) = realUniformMass L x := by
    simp [realUniformMass, hsymm x]
  simp only [Equiv.subLeft_apply, hindex, hneg]
  rw [← div_mul_eq_mul_div, indicator_div_card]

theorem correlation_indicator_right_sub_one_le {L : Finset G} (hL : L.Nonempty)
    (f : G → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) (t : G) :
    |correlation L f (realFinsetIndicator L) t - 1| ≤
      M * ∑ x, |realUniformMass L (x - t) - realUniformMass L x| := by
  rw [correlation_indicator_right_eq, ← sum_uniformMass_mul_eq_one hL f hsupport hsum]
  exact abs_sum_mul_sub_le _ _ _ hf

theorem convolution_indicator_sub_one_le {L : Finset G} (hL : L.Nonempty)
    (hsymm : ∀ x, -x ∈ L ↔ x ∈ L) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) (t : G) :
    |convolution L (realFinsetIndicator L) f t - 1| ≤
      M * ∑ x, |realUniformMass L (x - t) - realUniformMass L x| := by
  rw [convolution_indicator_eq L hsymm, ← sum_uniformMass_mul_eq_one hL f hsupport hsum]
  exact abs_sum_mul_sub_le _ _ _ hf

end LocalConvolution
end Erdos3

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem convolution_sub_left (L : Finset G) (f h g : G → ℝ) (t : G) :
    convolution L (fun x => f x - h x) g t = convolution L f g t - convolution L h g t := by
  unfold convolution
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, sub_div]

variable [DecidableEq G]

noncomputable def balancedFunction (L : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  f x - realFinsetIndicator L x

omit [AddCommGroup G] in
theorem normalized_cap_ge_one {L : Finset G} (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) : 1 ≤ M := by
  calc
    1 = ∑ x, realUniformMass L x * f x := (sum_uniformMass_mul_eq_one hL f hsupport hsum).symm
    _ ≤ ∑ x, realUniformMass L x * M := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf x)) (realUniformMass_nonneg L x)
    _ = M := by rw [← Finset.sum_mul, sum_realUniformMass hL, one_mul]

omit [DecidableEq G] in
theorem centered_convolution_error (L : Finset G) (f g : G → ℝ) (t : G) :
    (convolution L f g t - 1) - convolution L (balancedFunction L f) g t =
      convolution L (realFinsetIndicator L) g t - 1 := by
  unfold balancedFunction
  rw [convolution_sub_left]
  ring

omit [DecidableEq G] in
theorem centered_correlation_error_identity (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L f f t - (1 + correlation L (balancedFunction L f) (balancedFunction L f) t) =
      (correlation L f (realFinsetIndicator L) t - 1) +
      (correlation L (realFinsetIndicator L) f t - 1) -
      (correlation L (realFinsetIndicator L) (realFinsetIndicator L) t - 1) := by
  unfold balancedFunction
  rw [correlation_sub_self]
  ring

theorem centered_correlation_error_le {L : Finset G} (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M eta : ℝ} (hf : ∀ x, |f x| ≤ M) (heta : 0 ≤ eta) (t : G)
    (hTV : (∑ x, |realUniformMass L (x - t) - realUniformMass L x|) ≤ eta)
    (hTVneg : (∑ x, |realUniformMass L (x - (-t)) - realUniformMass L x|) ≤ eta) :
    |correlation L f f t - (1 + correlation L (balancedFunction L f) (balancedFunction L f) t)| ≤
      3 * M * eta := by
  have hM1 := normalized_cap_ge_one hL f hsupport hsum hf
  have hM : 0 ≤ M := by linarith
  have hright : |correlation L f (realFinsetIndicator L) t - 1| ≤ M * eta :=
    (correlation_indicator_right_sub_one_le hL f hsupport hsum hf t).trans
      (mul_le_mul_of_nonneg_left hTV hM)
  have hleft : |correlation L (realFinsetIndicator L) f t - 1| ≤ M * eta := by
    rw [correlation_swap]
    exact (correlation_indicator_right_sub_one_le hL f hsupport hsum hf (-t)).trans
      (mul_le_mul_of_nonneg_left hTVneg hM)
  have hIsupport : ∀ x, x ∉ L → realFinsetIndicator L x = 0 := by
    intro x hx
    simp [realFinsetIndicator, hx]
  have hIsum : ∑ x, realFinsetIndicator L x = L.card := by
    simp [realFinsetIndicator, _root_.Finset.univ_inter]
  have hIbound : ∀ x, |realFinsetIndicator L x| ≤ (1 : ℝ) := by
    intro x
    by_cases hx : x ∈ L <;> simp [realFinsetIndicator, hx]
  have hind : |correlation L (realFinsetIndicator L) (realFinsetIndicator L) t - 1| ≤ eta := by
    have h := correlation_indicator_right_sub_one_le hL (realFinsetIndicator L) hIsupport hIsum hIbound t
    exact (h.trans (mul_le_mul_of_nonneg_left hTV (by norm_num))).trans_eq (one_mul eta)
  rw [centered_correlation_error_identity]
  calc
    _ ≤ |correlation L f (realFinsetIndicator L) t - 1| +
        |correlation L (realFinsetIndicator L) f t - 1| +
        |correlation L (realFinsetIndicator L) (realFinsetIndicator L) t - 1| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M * eta + M * eta + eta := add_le_add (add_le_add hright hleft) hind
    _ ≤ 3 * M * eta := by nlinarith [mul_le_mul_of_nonneg_right hM1 heta]

end Erdos3.LocalConvolution

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem sum_uniformMass_mul_eq_expect (S : Finset G) (f : G → ℝ) :
    (∑ x, realUniformMass S x * f x) = 𝔼 x ∈ S, f x := by
  rw [Finset.expect_eq_sum_div_card]
  simp only [realUniformMass, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Finset.mul_sum]
  ring

variable [AddCommGroup G]

theorem expect_add_eq_shift_mass (S : Finset G) (f : G → ℝ) (t : G) :
    (𝔼 x ∈ S, f (x + t)) = ∑ x, realUniformMass S (x - t) * f x := by
  rw [← sum_uniformMass_mul_eq_expect]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro x
  simp

theorem abs_expect_add_sub_le (S : Finset G) (f : G → ℝ) (t : G)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |(𝔼 x ∈ S, f (x + t)) - 𝔼 x ∈ S, f x| ≤
      M * ∑ x, |realUniformMass S (x - t) - realUniformMass S x| := by
  rw [expect_add_eq_shift_mass, ← sum_uniformMass_mul_eq_expect]
  exact abs_sum_mul_sub_le _ _ f hf

end Erdos3

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

noncomputable def localMomentExponentFactor (delta : ℝ) : ℕ :=
  momentAmplificationFactor (delta ^ 2 / 8)

noncomputable def localMomentGain (delta : ℝ) : ℝ :=
  momentAmplificationGain (delta ^ 2 / 8) / 2

theorem localMomentExponentFactor_pos (delta : ℝ) : 0 < localMomentExponentFactor delta :=
  momentAmplificationFactor_pos _

theorem localMomentGain_pos (delta : ℝ) : 0 < localMomentGain delta :=
  div_pos (momentAmplificationGain_pos _) (by norm_num)

theorem localMomentGain_le_half (delta : ℝ) : localMomentGain delta ≤ 1 / 2 :=
  div_le_div_of_nonneg_right (momentAmplificationGain_le_one _) (by norm_num)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem local_alternatives_of_boundary
    (L S : Finset G) (hS : S.Nonempty) (f g : G → ℝ)
    {delta : ℝ} (hdelta : 0 < delta) {m : ℕ} (hm : 0 < m)
    (hconverror : ∀ s ∈ S, ∀ t ∈ S,
      |convolution L (realFinsetIndicator L) g (s + t) - 1| ≤ delta / 2)
    (hcorrerror : ∀ s ∈ S, ∀ t ∈ S,
      |correlation L f f (s - t) -
        (1 + correlation L (balancedFunction L f) (balancedFunction L f) (s - t))| ≤
          localMomentGain delta) :
    sumLp S (fun x => convolution L f g x - 1) (2 * m) ≤ delta ∨
      ∃ h : G → ℝ, (h = f ∨ h = g) ∧ ∃ m' : ℕ,
        0 < m' ∧ m ≤ m' ∧ m' ≤ localMomentExponentFactor delta * m ∧
        1 + localMomentGain delta ≤ differenceLp S (correlation L h h) (2 * m') := by
  classical
  by_cases hflat : sumLp S (fun x => convolution L f g x - 1) (2 * m) ≤ delta
  · exact Or.inl hflat
  right
  have hflatgt := lt_of_not_ge hflat
  have hp : 0 < 2 * m := by omega
  have heven : Even (2 * m) := ⟨m, by omega⟩
  have hfactor := localMomentExponentFactor_pos delta
  have hgain := localMomentGain_pos delta
  have hgainhalf := localMomentGain_le_half delta
  let f₁ := balancedFunction L f
  have hcompare : sumLp S (fun x => convolution L f g x - 1) (2 * m) ≤
      sumLp S (convolution L f₁ g) (2 * m) + delta / 2 := by
    apply sumLp_le_of_uniform_error hS _ _ hp (by positivity)
    intro s hs t ht
    rw [centered_convolution_error]
    exact hconverror s hs t ht
  have hlargeConv : delta / 2 ≤ sumLp S (convolution L f₁ g) (2 * m) := by linarith
  by_cases hg : 2 ≤ differenceLp S (correlation L g g) (2 * m)
  · refine ⟨g, Or.inr rfl, m, hm, le_rfl, ?_, ?_⟩
    · nlinarith
    · exact (show 1 + localMomentGain delta ≤ 2 by linarith).trans hg
  have hCS := convolution_sumLp_sq_le L S f₁ g hm
  have hconvSq := pow_le_pow_left₀ (show 0 ≤ delta / 2 by positivity) hlargeConv 2
  have hprod := mul_le_mul_of_nonneg_left (le_of_not_ge hg)
    (differenceLp_nonneg S (correlation L f₁ f₁) (2 * m))
  have hlarge : delta ^ 2 / 8 ≤ differenceLp S (correlation L f₁ f₁) (2 * m) := by nlinarith
  have hbeta : 0 < delta ^ 2 / 8 := by positivity
  have hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ S ×ˢ S, correlation L f₁ f₁ (x.1 - x.2) ^ k := by
    intro k
    simpa only [Finset.expect_product, differenceMoment] using differenceMoment_self_nonneg L S f₁ k
  have hunbalance := finiteSetLp_unbalance (S ×ˢ S)
    (fun x => correlation L f₁ f₁ (x.1 - x.2)) hbeta hp heven hmom hlarge
  have hindex : momentAmplificationFactor (delta ^ 2 / 8) * (2 * m) =
      2 * (localMomentExponentFactor delta * m) := by
    unfold localMomentExponentFactor
    ring
  rw [hindex] at hunbalance
  change 1 + momentAmplificationGain (delta ^ 2 / 8) ≤
    differenceLp S (fun x => 1 + correlation L f₁ f₁ x) (2 * (localMomentExponentFactor delta * m)) at hunbalance
  have hm' : 0 < localMomentExponentFactor delta * m := Nat.mul_pos hfactor hm
  have htransfer := differenceLp_le_of_uniform_error hS
    (fun x => 1 + correlation L f₁ f₁ x) (correlation L f f)
    (show 0 < 2 * (localMomentExponentFactor delta * m) by omega) hgain.le
    (fun s hs t ht => by simpa only [f₁, abs_sub_comm] using hcorrerror s hs t ht)
  refine ⟨f, Or.inl rfl, localMomentExponentFactor delta * m, hm', ?_, le_rfl, ?_⟩
  · nlinarith
  unfold localMomentGain
  unfold localMomentGain at htransfer
  linarith

end Erdos3.LocalConvolution

end

section

namespace Erdos3

open scoped BigOperators

theorem abs_unit_weighted_mul_le {u v b M : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hb : |b| ≤ M) :
    |u * v * b| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg b).trans hb
  rw [abs_mul, abs_of_nonneg (mul_nonneg hu.1 hv.1)]
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hu.1 hv.1)).trans
    ((mul_le_mul_of_nonneg_right
      ((mul_le_mul hu.2 hv.2 hv.1 (by norm_num)).trans_eq (one_mul 1)) hM).trans_eq (one_mul M))

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem abs_expect_pair_add_sub_le (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    (F : G → G → ℝ) (r s : G) {M etaA etaB : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x y, |F x y| ≤ M)
    (hAshift : (∑ x, |realUniformMass A (x - r) - realUniformMass A x|) ≤ etaA)
    (hBshift : (∑ y, |realUniformMass B (y - s) - realUniformMass B y|) ≤ etaB) :
    |(𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + s)) -
      𝔼 x ∈ A, 𝔼 y ∈ B, F x y| ≤ M * (etaA + etaB) := by
  have hfirst : |(𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + s)) -
      𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)| ≤ M * etaA := by
    exact (abs_expect_add_sub_le A (fun x => 𝔼 y ∈ B, F x (y + s)) r
      (fun x => abs_expect_le_of_bound B hB _ (fun y _ => hF x (y + s)))).trans
        (mul_le_mul_of_nonneg_left hAshift hM)
  have hsecond : |(𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)) -
      𝔼 x ∈ A, 𝔼 y ∈ B, F x y| ≤ M * etaB := by
    apply abs_expect_sub_expect_le A hA
    intro x _
    exact (abs_expect_add_sub_le B (F x) s (hF x)).trans
      (mul_le_mul_of_nonneg_left hBshift hM)
  calc
    _ ≤ |(𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + s)) -
          𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)| +
        |(𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)) -
          𝔼 x ∈ A, 𝔼 y ∈ B, F x y| := abs_sub_le _ _ _
    _ ≤ M * etaA + M * etaB := add_le_add hfirst hsecond
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem expect_neg_add_eq (L : Finset G) (hL : -L = L) (f : G → ℝ) (t : G) :
    (𝔼 x ∈ L, f (-x + t)) = 𝔼 x ∈ L, f (x + t) := by
  have h := Finset.expect_neg_index L (fun x => f (x + t))
  rw [hL] at h
  exact h.symm

theorem reflected_average_sub_le (L : Finset G) (hL : -L = L) (f : G → ℝ) (t : G)
    {M eta : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M)
    (hTV : (∑ x, |realUniformMass L (x - t) - realUniformMass L x|) ≤ eta) :
    (𝔼 x ∈ L, f x) - M * eta ≤ 𝔼 x ∈ L, f (-x + t) := by
  rw [expect_neg_add_eq L hL f t]
  have h := (abs_expect_add_sub_le L f t hf).trans (mul_le_mul_of_nonneg_left hTV hM)
  have hlower := (abs_le.mp h).1
  linarith

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def replacementIntegral (D Q C : Finset G) (a f g : G → ℝ) : ℝ :=
  𝔼 z ∈ Q, 𝔼 x ∈ D, 𝔼 t ∈ C, f x * g (z + t) * a (x + (z + t))

theorem replacementIntegral_weighted (D Q C : Finset G) (a f g : G → ℝ) :
    replacementIntegral D Q C a f g =
      𝔼 x ∈ D, f x * (𝔼 t ∈ C, 𝔼 z ∈ Q, g (z + t) * a (x + (z + t))) := by
  unfold replacementIntegral
  rw [Finset.expect_comm Q D]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_comm Q C]
  simp_rw [mul_assoc, ← Finset.mul_expect]

variable [DecidableEq G]

theorem replacementIntegral_eq_cells (D Q C : Finset G) (a f g : G → ℝ) :
    replacementIntegral D Q C a f g =
      𝔼 z ∈ Q, bilinearIntegral D (C.image (fun t => z + t)) a f g := by
  apply Finset.expect_congr rfl
  intro z _
  unfold bilinearIntegral
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]

variable [Fintype G]

theorem abs_replacementIntegral_sub_le (D Q C : Finset G) (hC : C.Nonempty)
    (a f g : G → ℝ) {M eta : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ D, 0 ≤ f x)
    (htest : ∀ x ∈ D, ∀ y, |g y * a (x + y)| ≤ M)
    (hTV : ∀ t ∈ C,
      (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    |replacementIntegral D Q C a f g - bilinearIntegral D Q a f g| ≤
      M * eta * (𝔼 x ∈ D, f x) := by
  have hpoint (x : G) (hx : x ∈ D) :
      |(𝔼 t ∈ C, 𝔼 z ∈ Q, g (z + t) * a (x + (z + t))) -
        𝔼 z ∈ Q, g z * a (x + z)| ≤ M * eta := by
    calc
      _ = |(𝔼 t ∈ C, 𝔼 z ∈ Q, g (z + t) * a (x + (z + t))) -
          𝔼 _t ∈ C, 𝔼 z ∈ Q, g z * a (x + z)| := by
        rw [Finset.expect_const hC]
      _ ≤ M * eta := by
        apply abs_expect_sub_expect_le C hC
        intro t ht
        exact (abs_expect_add_sub_le Q (fun y => g y * a (x + y)) t (htest x hx)).trans
          (mul_le_mul_of_nonneg_left (hTV t ht) hM)
  rw [replacementIntegral_weighted]
  unfold bilinearIntegral
  simp_rw [mul_assoc, ← Finset.mul_expect]
  simpa only [mul_assoc] using abs_weighted_expect_sub_le D f _ _ hf hpoint

theorem abs_replacementIntegral_sub_le_of_unit_weights
    (D Q C : Finset G) (hD : D.Nonempty) (hC : C.Nonempty)
    (a f g : G → ℝ) {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hTV : ∀ t ∈ C,
      (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    |replacementIntegral D Q C a f g - bilinearIntegral D Q a f g| ≤ M * eta := by
  have htest (x : G) (_hx : x ∈ D) (y : G) : |g y * a (x + y)| ≤ M := by
    rw [abs_mul, abs_of_nonneg (hg y).1]
    exact (mul_le_mul_of_nonneg_left (ha _) (hg y).1).trans
      ((mul_le_mul_of_nonneg_right (hg y).2 hM).trans_eq (one_mul M))
  have hmean : (𝔼 x ∈ D, f x) ≤ 1 :=
    (Finset.expect_le_expect (fun x (_ : x ∈ D) => (hf x).2)).trans_eq
      (Finset.expect_const hD 1)
  exact (abs_replacementIntegral_sub_le D Q C hC a f g hM
    (fun x _ => (hf x).1) htest hTV).trans
      ((mul_le_mul_of_nonneg_left hmean (mul_nonneg hM heta)).trans_eq (mul_one _))

theorem abs_slice_sub_replacement_le
    (A Q D C : Finset G) (hD : D.Nonempty) (hC : C.Nonempty)
    (a f g : G → ℝ) {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hsupport : ∀ x, x ∉ A → f x = 0)
    (hTV : ∀ t ∈ C,
      (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    |bilinearIntegral A Q a (Peeling.slice D f) g -
      (D.card : ℝ) / A.card * replacementIntegral D Q C a f g| ≤
      (D.card : ℝ) / A.card * (M * eta) := by
  rw [bilinearIntegral_slice_scale A Q D a f g hsupport, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (D.card : ℝ) / A.card), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (abs_replacementIntegral_sub_le_of_unit_weights D Q C hD hC a f g hM heta ha hf hg hTV)
    (by positivity)

end Erdos3.CellRefinement

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem smoothed_correlation_le_square_mean
    (L R C : Finset G) (hL : L.Nonempty) (hR : R.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M eta : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hTV : ∀ c ∈ C, ∀ d ∈ C,
      (∑ x, |realUniformMass R (x - (c - d)) - realUniformMass R x|) ≤ eta)
    (z : G) :
    (𝔼 t ∈ R, correlation L f f (z + t)) ≤
      (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.card + M ^ 2 * eta := by
  have hbound (x : G) : |correlation L f f x| ≤ M ^ 2 := by
    simpa only [pow_one, Nat.mul_one] using abs_correlation_self_pow_le L hL f hsupport hf x 1
  have hshift (c : G) (hc : c ∈ C) (d : G) (hd : d ∈ C) :
      (𝔼 t ∈ R, correlation L f f (z + t)) - M ^ 2 * eta ≤
        𝔼 t ∈ R, correlation L f f (z + t + c - d) := by
    have h := (abs_expect_add_sub_le R (fun t => correlation L f f (z + t)) (c - d)
      (fun t => hbound (z + t))).trans (mul_le_mul_of_nonneg_left (hTV c hc d hd) (sq_nonneg M))
    have hlower := (abs_le.mp h).1
    have hindex (t : G) : z + (t + (c - d)) = z + t + c - d := by abel
    simp_rw [hindex] at hlower
    linarith
  have havg := Finset.expect_le_expect (fun c (hc : c ∈ C) =>
    Finset.expect_le_expect (fun d (hd : d ∈ C) => hshift c hc d hd))
  simp only [Finset.expect_const hC] at havg
  have hreorder :
      (𝔼 c ∈ C, 𝔼 d ∈ C, 𝔼 t ∈ R, correlation L f f (z + t + c - d)) =
        𝔼 t ∈ R, 𝔼 c ∈ C, 𝔼 d ∈ C, correlation L f f (z + t + c - d) := by
    calc
      _ = 𝔼 c ∈ C, 𝔼 t ∈ R, 𝔼 d ∈ C, correlation L f f (z + t + c - d) := by
        apply Finset.expect_congr rfl
        intro c _
        exact Finset.expect_comm C R _
      _ = _ := Finset.expect_comm C R _
  rw [hreorder] at havg
  have henergy := Finset.expect_le_expect (fun t (_ : t ∈ R) =>
    opposite_average_correlation_le_square_mean L C f (z + t))
  rw [Finset.expect_const hR] at henergy
  linarith

theorem triple_smoothed_correlation_le_square_mean
    (L A B R C : Finset G) (hL : L.Nonempty) (hA : A.Nonempty) (hB : B.Nonempty)
    (hR : R.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M eta : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hTV : ∀ c ∈ C, ∀ d ∈ C,
      (∑ x, |realUniformMass R (x - (c - d)) - realUniformMass R x|) ≤ eta) :
    (𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R, correlation L f f (a - b + t)) ≤
      (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.card + M ^ 2 * eta := by
  have h := Finset.expect_le_expect (fun a (_ : a ∈ A) =>
    Finset.expect_le_expect (fun b (_ : b ∈ B) =>
      smoothed_correlation_le_square_mean L R C hL hR hC f hsupport hf hTV (a - b)))
  simpa only [Finset.expect_const hA, Finset.expect_const hB] using h

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped NNReal

theorem exists_localMomentScale (rank : ℕ) {M delta : ℝ}
    (hM : 0 < M) (hdelta : 0 < delta) :
    ∃ kappa : ℝ≥0, 0 < kappa ∧
      kappa + kappa ≤ 1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      1200 * (max rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ) * M ≤
        min (delta / 2) (localMomentGain delta) := by
  let d : ℝ := (max rank 1 : ℕ)
  let c : ℝ := min (delta / 2) (localMomentGain delta)
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := lt_min (by positivity) (localMomentGain_pos delta)
  let r : ℝ := min (1 / (400 * d)) (c / (2400 * d * M))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let kappa := r.toNNReal
  have hkappa : (kappa : ℝ) = r := Real.coe_toNNReal r hr.le
  have hr₁ : r * (400 * d) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hr₂ : r * (2400 * d * M) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨kappa, Real.toNNReal_pos.mpr hr, ?_, ?_⟩
  · apply NNReal.coe_le_coe.mp
    push_cast
    rw [hkappa]
    have hdcast : max (rank : ℝ) 1 = d := by simp [d]
    rw [hdcast]
    change r + r ≤ 1 / (100 * (2 * d))
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  · rw [NNReal.coe_add, hkappa]
    change 1200 * d * (r + r) * M ≤ c
    nlinarith

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TranslatedLocalAverage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem exists_translated_local_average
    (S T : Finset G) (hS : S.Nonempty) (hT : T.Nonempty) (f : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M)
    (hTV : ∀ t ∈ T, (∑ x, |realUniformMass S (x - t) - realUniformMass S x|) ≤ eta) :
    ∃ b ∈ S, (𝔼 a ∈ S, 𝔼 x ∈ S, f (a - x)) - M * eta ≤
      𝔼 a ∈ S, 𝔼 t ∈ T, f (a - (b + t)) := by
  have hsingle (a t : G) (ht : t ∈ T) :
      (𝔼 b ∈ S, f (a - b)) - M * eta ≤ 𝔼 b ∈ S, f (a - (b + t)) := by
    have h := (abs_expect_add_sub_le S (fun b => f (a - b)) t
      (fun b => hf (a - b))).trans (mul_le_mul_of_nonneg_left (hTV t ht) hM)
    have hlower := (abs_le.mp h).1
    linarith
  have hlocal (t : G) (ht : t ∈ T) :
      (𝔼 a ∈ S, 𝔼 b ∈ S, f (a - b)) - M * eta ≤
        𝔼 a ∈ S, 𝔼 b ∈ S, f (a - (b + t)) := by
    have h := Finset.expect_le_expect (fun a (_ : a ∈ S) => hsingle a t ht)
    simpa only [Finset.expect_sub_distrib, Finset.expect_const hS] using h
  have hglobal := Finset.expect_le_expect hlocal
  rw [Finset.expect_const hT] at hglobal
  have hreorder : (𝔼 t ∈ T, 𝔼 a ∈ S, 𝔼 b ∈ S, f (a - (b + t))) =
      𝔼 b ∈ S, 𝔼 a ∈ S, 𝔼 t ∈ T, f (a - (b + t)) := by
    calc
      _ = 𝔼 a ∈ S, 𝔼 b ∈ S, 𝔼 t ∈ T, f (a - (b + t)) := by
        rw [Finset.expect_comm T S]
        apply Finset.expect_congr rfl
        intro a _
        exact Finset.expect_comm T S _
      _ = _ := Finset.expect_comm S S _
  exact Finset.exists_le_of_le_expect hS (hglobal.trans_eq hreorder)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CyclicProgressionCoordinates
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3.BohrProgression

namespace CyclicCenteredGAP

variable {N : ℕ}

def minParam (Q : CyclicCenteredGAP N) : Q.Param := fun _ => 0

def unitParam (Q : CyclicCenteredGAP N) (i : Fin Q.rank)
    (hi : 0 < Q.radius i) : Q.Param := fun j =>
  if hji : j = i then ⟨1, by subst j; omega⟩ else 0

def predParam (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) : Q.Param := fun j =>
  if hji : j = i then
    ⟨(x i : ℕ) - 1, by
      subst j
      have hx := (x i).isLt
      omega⟩
  else x j

@[simp] lemma minParam_apply (Q : CyclicCenteredGAP N) (i : Fin Q.rank) :
    (Q.minParam i : ℕ) = 0 := rfl

@[simp] lemma unitParam_apply_self (Q : CyclicCenteredGAP N)
    (i : Fin Q.rank) (hi : 0 < Q.radius i) :
    (Q.unitParam i hi i : ℕ) = 1 := by
  simp [unitParam]

@[simp] lemma unitParam_apply_ne (Q : CyclicCenteredGAP N)
    (i j : Fin Q.rank) (hi : 0 < Q.radius i) (hji : j ≠ i) :
    (Q.unitParam i hi j : ℕ) = 0 := by
  simp [unitParam, hji]

@[simp] lemma predParam_apply_self (Q : CyclicCenteredGAP N)
    (x : Q.Param) (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) :
    (Q.predParam x i hi i : ℕ) = (x i : ℕ) - 1 := by
  simp [predParam]

@[simp] lemma predParam_apply_ne (Q : CyclicCenteredGAP N)
    (x : Q.Param) (i j : Fin Q.rank) (hi : 0 < (x i : ℕ))
    (hji : j ≠ i) :
    (Q.predParam x i hi j : ℕ) = x j := by
  simp [predParam, hji]

lemma eval_eq_eval_minParam_add_sum {N : ℕ} [NeZero N]
    (Q : CyclicCenteredGAP N) (x : Q.Param) :
    Q.eval x = Q.eval Q.minParam +
      ∑ i, (x i : ZMod N) * Q.step i := by
  simp only [eval, coeff, minParam, Fin.val_zero,
    Nat.cast_zero, Int.cast_sub, Int.cast_natCast,
    zero_sub]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Int.cast_neg, Int.cast_natCast]
  ring

lemma eval_unitParam {N : ℕ} [NeZero N]
    (Q : CyclicCenteredGAP N) (i : Fin Q.rank) (hi : 0 < Q.radius i) :
    Q.eval (Q.unitParam i hi) = Q.eval Q.minParam + Q.step i := by
  rw [Q.eval_eq_eval_minParam_add_sum]
  congr 1
  rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
  simp only [unitParam_apply_self, Nat.cast_one, one_mul]
  have hzero : ∑ j ∈ Finset.univ.erase i,
      ((Q.unitParam i hi j : ℕ) : ZMod N) * Q.step j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by
      exact Finset.ne_of_mem_erase hj
    simp [Q.unitParam_apply_ne i j hi hji]
  rw [hzero, zero_add]

lemma eval_predParam_add_eval_unitParam {N : ℕ} [NeZero N]
    (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ))
    (hradius : 0 < Q.radius i) :
    Q.eval (Q.predParam x i hi) + Q.eval (Q.unitParam i hradius) =
      Q.eval x + Q.eval Q.minParam := by
  have hpred := Q.eval_eq_eval_minParam_add_sum (Q.predParam x i hi)
  have hunit := Q.eval_unitParam i hradius
  have hx := Q.eval_eq_eval_minParam_add_sum x
  rw [hpred, hunit, hx]
  have hsum :
      (∑ j, ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j) +
          Q.step i =
        ∑ j, (x j : ZMod N) * Q.step j := by
    rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add (Finset.univ)
      (fun j => (x j : ZMod N) * Q.step j) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j =
      ∑ j ∈ Finset.univ.erase i, (x j : ZMod N) * Q.step j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [Q.predParam_apply_ne x i j hi hji]
    rw [hrest, Q.predParam_apply_self]
    have hxi : (x i : ℕ) - 1 + 1 = x i := Nat.sub_add_cancel hi
    rw [← hxi]
    push_cast
    ring
  calc
    Q.eval Q.minParam +
          (∑ j, ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j) +
          (Q.eval Q.minParam + Q.step i) =
        Q.eval Q.minParam + Q.eval Q.minParam +
          ((∑ j, ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j) +
            Q.step i) := by abel
    _ = Q.eval Q.minParam + Q.eval Q.minParam +
          ∑ j, (x j : ZMod N) * Q.step j := by rw [hsum]
    _ = Q.eval Q.minParam + (∑ j, (x j : ZMod N) * Q.step j) +
          Q.eval Q.minParam := by abel

lemma sum_predParam_add_one (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) :
    (∑ j, (Q.predParam x i hi j : ℕ)) + 1 = ∑ j, (x j : ℕ) := by
  rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add (Finset.univ)
    (fun j => (x j : ℕ)) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (Q.predParam x i hi j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (x j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Q.predParam_apply_ne x i j hi (Finset.ne_of_mem_erase hj)
  rw [hrest, Q.predParam_apply_self]
  omega

end CyclicCenteredGAP

end Erdos3.BohrProgression

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicProgressionHom
noncomputable section
namespace OAI

section

namespace Erdos3.BohrProgression.CyclicCenteredGAP

open scoped BigOperators

variable {N : ℕ} {G : Type*} [AddCommGroup G]

lemma sum_predParam_smul_add (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) (v : Fin Q.rank → G) :
    (∑ j, (Q.predParam x i hi j : ℕ) • v j) + v i = ∑ j, (x j : ℕ) • v j := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add (Finset.univ)
    (fun j => (x j : ℕ) • v j) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (Q.predParam x i hi j : ℕ) • v j =
      ∑ j ∈ Finset.univ.erase i, (x j : ℕ) • v j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Q.predParam_apply_ne x i j hi (Finset.ne_of_mem_erase hj)]
  have hterm : ((x i : ℕ) - 1) • v i + v i = (x i : ℕ) • v i := by
    simpa only [add_nsmul, one_nsmul] using
      congrArg (fun n : ℕ => n • v i) (Nat.sub_add_cancel hi)
  rw [hrest, Q.predParam_apply_self, add_assoc, hterm]

noncomputable def freimanStep (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (i : Fin Q.rank) : G :=
  if hi : 0 < Q.radius i then L (Q.eval (Q.unitParam i hi)) - L (Q.eval Q.minParam)
  else 0

noncomputable def freimanAffine (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (x : Q.Param) : G :=
  L (Q.eval Q.minParam) + ∑ i, (x i : ℕ) • Q.freimanStep L i

lemma freimanAffine_pred_add_step (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (x : Q.Param) (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) :
    Q.freimanAffine L x = Q.freimanAffine L (Q.predParam x i hi) + Q.freimanStep L i := by
  unfold freimanAffine
  rw [add_assoc, Q.sum_predParam_smul_add]

theorem freimanAffine_eq [NeZero N] (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t))
    (x : Q.Param) : Q.freimanAffine L x = L (Q.eval x) := by
  classical
  induction hweight : (∑ i, (x i : ℕ)) using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hk : k = 0
    · have hsumzero : ∑ i, (x i : ℕ) = 0 := hweight.trans hk
      have hxzero (i : Fin Q.rank) : (x i : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
          hsumzero i (Finset.mem_univ i)
      have hx : x = Q.minParam := by
        funext i
        apply Fin.ext
        exact hxzero i
      subst x
      simp [freimanAffine, minParam]
    · have hsumpos : 0 < ∑ i, (x i : ℕ) := by omega
      rw [Finset.sum_pos_iff_of_nonneg (by simp)] at hsumpos
      obtain ⟨i, _hiuniv, hi⟩ := hsumpos
      have hradius : 0 < Q.radius i := by
        have hix := (x i).isLt
        change (x i : ℕ) < 2 * Q.radius i + 1 at hix
        omega
      let y := Q.predParam x i hi
      have hyweight : (∑ j, (y j : ℕ)) + 1 = ∑ j, (x j : ℕ) :=
        Q.sum_predParam_add_one x i hi
      have hylt : (∑ j, (y j : ℕ)) < k := by omega
      have ihy : Q.freimanAffine L y = L (Q.eval y) := ih _ hylt y rfl
      have hrel := hadd y (Q.unitParam i hradius) x Q.minParam
        (Q.eval_predParam_add_eval_unitParam x i hi hradius)
      rw [Q.freimanAffine_pred_add_step L x i hi, ihy]
      simp only [freimanStep, dite_eq_left hradius]
      calc
        L (Q.eval y) + (L (Q.eval (Q.unitParam i hradius)) - L (Q.eval Q.minParam)) =
            (L (Q.eval y) + L (Q.eval (Q.unitParam i hradius))) - L (Q.eval Q.minParam) := by abel
        _ = L (Q.eval x) := by rw [hrel, add_sub_cancel_right]

end Erdos3.BohrProgression.CyclicCenteredGAP

end

section

namespace Erdos3.BohrProgression.CyclicCenteredGAP

open scoped BigOperators

variable {N : ℕ} {G : Type*} [AddCommGroup G]

def centerParam (Q : CyclicCenteredGAP N) : Q.Param := fun i => ⟨Q.radius i, by omega⟩

@[simp] lemma eval_centerParam (Q : CyclicCenteredGAP N) : Q.eval Q.centerParam = 0 := by
  simp [eval, coeff, centerParam]

lemma eval_mem_carrier (Q : CyclicCenteredGAP N) (x : Q.Param) : Q.eval x ∈ Q.carrier :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

lemma coeff_injective (Q : CyclicCenteredGAP N) : Function.Injective Q.coeff := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  simp only [coeff] at hi
  omega

noncomputable def coefficientBox (Q : CyclicCenteredGAP N) : Finset (Fin Q.rank → ℤ) :=
  Finset.univ.image Q.coeff

lemma mem_coefficientBox (Q : CyclicCenteredGAP N) {z : Fin Q.rank → ℤ} :
    z ∈ Q.coefficientBox ↔ ∃ x : Q.Param, Q.coeff x = z := by
  simp [coefficientBox]

lemma mem_coefficientBox_iff_abs_le (Q : CyclicCenteredGAP N) {z : Fin Q.rank → ℤ} :
    z ∈ Q.coefficientBox ↔ ∀ i, |z i| ≤ (Q.radius i : ℤ) := by
  rw [Q.mem_coefficientBox]
  constructor
  · rintro ⟨x, rfl⟩
    exact Q.coeff_abs_le x
  · intro hz
    let x : Q.Param := fun i => ⟨(z i + Q.radius i).toNat, by
      have hi := abs_le.mp (hz i)
      omega⟩
    refine ⟨x, ?_⟩
    funext i
    have hi := abs_le.mp (hz i)
    dsimp [coeff, x]
    omega

noncomputable def freimanHom (Q : CyclicCenteredGAP N) (L : ZMod N → G) :
    (Fin Q.rank → ℤ) →+ G where
  toFun z := ∑ i, z i • Q.freimanStep L i
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul, Finset.sum_add_distrib]

theorem freimanHom_coeff [NeZero N] (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (hzero : L 0 = 0)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t))
    (x : Q.Param) : Q.freimanHom L (Q.coeff x) = L (Q.eval x) := by
  have hx := Q.freimanAffine_eq L hadd x
  have hc := Q.freimanAffine_eq L hadd Q.centerParam
  simp only [freimanAffine, centerParam, eval_centerParam, hzero] at hc
  have heq : Q.freimanHom L (Q.coeff x) =
      (∑ i, (x i : ℕ) • Q.freimanStep L i) -
        ∑ i, Q.radius i • Q.freimanStep L i := by
    change (∑ i, Q.coeff x i • Q.freimanStep L i) = _
    simp only [coeff, sub_zsmul, natCast_zsmul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [heq]
  change L (Q.eval Q.minParam) + (∑ i, (x i : ℕ) • Q.freimanStep L i) = _ at hx
  have hbase : L (Q.eval Q.minParam) = -(∑ i, Q.radius i • Q.freimanStep L i) :=
    eq_neg_of_add_eq_zero_left hc
  rw [hbase] at hx
  simpa only [sub_eq_add_neg, add_comm] using hx

theorem freimanHom_injOn [NeZero N] (Q : CyclicCenteredGAP N) (hQ : Q.Proper)
    (L : ZMod N → G) (hL : Set.InjOn L (Q.carrier : Set _)) (hzero : L 0 = 0)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t)) :
    Set.InjOn (Q.freimanHom L) (Q.coefficientBox : Set _) := by
  intro z hz w hw hzw
  obtain ⟨x, rfl⟩ := Q.mem_coefficientBox.mp hz
  obtain ⟨y, rfl⟩ := Q.mem_coefficientBox.mp hw
  rw [Q.freimanHom_coeff L hzero hadd, Q.freimanHom_coeff L hzero hadd] at hzw
  exact congrArg Q.coeff (hQ (hL (Q.eval_mem_carrier x) (Q.eval_mem_carrier y) hzw))

theorem image_freimanHom [NeZero N] [DecidableEq G] (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (hzero : L 0 = 0)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t)) :
    Q.coefficientBox.image (Q.freimanHom L) = Q.carrier.image L := by
  classical
  simp only [coefficientBox, carrier, Finset.image_image]
  apply Finset.image_congr
  intro x _
  exact Q.freimanHom_coeff L hzero hadd x

end Erdos3.BohrProgression.CyclicCenteredGAP

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SpatialGridVolume
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem spatialGrid_card_le {A I : Type*} [Fintype A] [Fintype I]
    (H : A → ℝ) (hH : ∀ a, 1 ≤ H a)
    (t : Finset (A → (Unit ⊕ I) → ℤ))
    (ht : ∀ v ∈ t, ∀ a i, |((spatialStar (v a) i : ℤ) : ℝ) / H a| ≤ 1) :
    (t.card : ℝ) ≤ 5^(Fintype.card A * Fintype.card (Unit ⊕ I)) *
      (∏ a, ∏ _i : Unit ⊕ I, H a) := by
  classical
  let box := Fintype.piFinset (fun a => centeredIntegerBox (fun _ : Unit ⊕ I => ⌈H a⌉₊))
  have hc : t.card ≤ box.card := by
    apply Finset.card_le_card_of_injOn (fun v a => spatialStar (v a))
    · intro v hv
      apply Fintype.mem_piFinset.mpr
      intro a
      apply (mem_centeredIntegerBox _ _).mpr
      intro i
      have hpos : 0 < H a := lt_of_lt_of_le zero_lt_one (hH a)
      have hx := ht v hv a i
      rw [abs_div, abs_of_pos hpos] at hx
      have hb : |((spatialStar (v a) i : ℤ) : ℝ)| ≤ H a := (div_le_one hpos).mp hx
      exact_mod_cast hb.trans (Nat.le_ceil (H a))
    · intro v _ w _ he
      funext a
      have h := congrArg spatialUnstar (congrFun he a)
      simpa only [spatialUnstar_star] using h
  have hc' : (t.card : ℝ) ≤ ∏ a, ∏ _i : Unit ⊕ I, (2 * (⌈H a⌉₊ : ℝ) + 1) := by
    dsimp [box] at hc
    simp only [Fintype.card_piFinset, card_centeredIntegerBox] at hc
    exact_mod_cast hc
  calc
    _ ≤ ∏ a, ∏ _i : Unit ⊕ I, (2 * (⌈H a⌉₊ : ℝ) + 1) := hc'
    _ ≤ ∏ a, ∏ _i : Unit ⊕ I, (5 * H a) := by
      apply Finset.prod_le_prod₀
      · intro a _
        exact Finset.prod_nonneg (fun _ _ => by positivity)
      · intro a _
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        have hb := Nat.ceil_lt_add_one (show 0 ≤ H a by linarith [hH a])
        linarith [hH a]
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [← pow_mul, Nat.mul_comm]

theorem spatialGrid_error_le {A I : Type*} [Fintype A] [Fintype I]
    (H : A → ℝ) (hH : ∀ a, 1 ≤ H a)
    (t : Finset (A → (Unit ⊕ I) → ℤ))
    (ht : ∀ v ∈ t, ∀ a i, |((spatialStar (v a) i : ℤ) : ℝ) / H a| ≤ 1)
    {E : ℝ} (hE : 0 ≤ E) :
    E / (∏ a, ∏ _i : Unit ⊕ I, H a) * t.card ≤
      5^(Fintype.card A * Fintype.card (Unit ⊕ I)) * E := by
  have hpos : 0 < ∏ a, ∏ _i : Unit ⊕ I, H a :=
    Finset.prod_pos (fun a _ => Finset.prod_pos (fun _ _ => lt_of_lt_of_le zero_lt_one (hH a)))
  have hc := mul_le_mul_of_nonneg_left (spatialGrid_card_le H hH t ht)
    (div_nonneg hE hpos.le)
  calc
    _ ≤ E / (∏ a, ∏ _i : Unit ⊕ I, H a) *
        (5^(Fintype.card A * Fintype.card (Unit ⊕ I)) *
          (∏ a, ∏ _i : Unit ⊕ I, H a)) := hc
    _ = _ := by field_simp [hpos.ne']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IndependentPMFOption
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem independentProductPMF_option {B X : Type*} [Fintype B]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Option B → PMF X) :
    independentProductPMF p = (p none).bind (fun c =>
      (independentProductPMF (fun b => p (some b))).map
        (fun x q => q.elim c x)) := by
  ext z
  have hz : (fun q : Option B => q.elim (z none) (fun b => z (some b))) = z := by
    funext q
    cases q <;> rfl
  have hinj (c : X) : Function.Injective (fun (x : B → X) (q : Option B) => q.elim c x) := by
    intro x y h
    funext b
    exact congrFun h (some b)
  rw [PMF.bind_apply, tsum_eq_single (z none)]
  · have hm := pmf_map_injective_at (independentProductPMF (fun b => p (some b)))
      (fun (x : B → X) (q : Option B) => q.elim (z none) x) (hinj (z none))
      (fun b => z (some b))
    rw [hz] at hm
    rw [hm]
    simp only [independentProductPMF_apply, Fintype.prod_option]
  · intro c hc
    have hr : z ∉ Set.range (fun (x : B → X) (q : Option B) => q.elim c x) := by
      rintro ⟨x, he⟩
      exact hc (congrFun he none)
    rw [pmf_map_zero_off_range _ _ _ hr, mul_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedTriangularSum
noncomputable section
namespace OAI

section

namespace Erdos3.TriangularSlots

open scoped BigOperators

variable {d : ℕ} (A : TriangularSlots d)

theorem tsum_eq_at_of_residual_bound (f : (Fin d → ℝ) → ℝ) {R : ℝ}
    (hgap : R + R < 1) (hsupport : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (b : Fin d → ℤ) (hb : ∀ i, |A.residual b i| ≤ R) :
    (∑' z, f (A.residual z)) = f (A.residual b) := by
  apply tsum_eq_single b
  intro z hzb
  by_contra hz
  exact hzb (A.integer_unique hgap (hsupport _ hz) hb)

theorem tsum_approx_finite_family {I : Type*} [Fintype I]
    (f : (Fin d → ℝ) → ℝ) (g : I → (Fin d → ℝ) → ℝ) (c : I → ℝ)
    {R ε : ℝ} (hgap : R + R < 1) (hε : 0 ≤ ε)
    (hf : ∀ x, f x ≠ 0 → ∀ j, |x j| ≤ R)
    (hg : ∀ i x, g i x ≠ 0 → ∀ j, |x j| ≤ R)
    (happrox : ∀ x, |f x - ∑ i, c i * g i x| ≤ ε) :
    |(∑' z, f (A.residual z)) - ∑ i, c i * ∑' z, g i (A.residual z)| ≤ ε := by
  classical
  by_cases h : ∃ z : Fin d → ℤ, f (A.residual z) ≠ 0 ∨ ∃ i, g i (A.residual z) ≠ 0
  · obtain ⟨z, hz⟩ := h
    have hb : ∀ j, |A.residual z j| ≤ R := by
      rcases hz with hz | ⟨i, hi⟩
      · exact hf _ hz
      · exact hg i _ hi
    rw [A.tsum_eq_at_of_residual_bound f hgap hf z hb]
    simp_rw [A.tsum_eq_at_of_residual_bound _ hgap (hg _) z hb]
    exact happrox _
  · have hfzero (z : Fin d → ℤ) : f (A.residual z) = 0 := by
      by_contra hz
      exact h ⟨z, Or.inl hz⟩
    have hgzero (i : I) (z : Fin d → ℤ) : g i (A.residual z) = 0 := by
      by_contra hz
      exact h ⟨z, Or.inr ⟨i, hz⟩⟩
    simp only [hfzero, hgzero, tsum_zero, mul_zero, Finset.sum_const_zero, sub_self, abs_zero]
    exact hε

end Erdos3.TriangularSlots

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerRepresentativeFraction
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integer_fraction_eq_zmod_val {N : ℕ} [NeZero N] (a : ℤ) :
    Int.fract ((a : ℝ) / N) = (((a : ZMod N).val : ℝ) / N) := by
  rw [Int.fract_div_intCast_eq_div_intCast_mod]
  exact congrArg (fun z : ℤ => (z : ℝ) / N) (ZMod.val_intCast a).symm

theorem integer_sub_floor_eq_zmod_val {N : ℕ} [NeZero N] (a : ℤ) :
    a - (N : ℤ) * ⌊(a : ℝ) / N⌋ = ((a : ZMod N).val : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast, ZMod.val_intCast]
  have h := Int.emod_add_mul_ediv a (N : ℤ)
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedPatchKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem lipschitz_mul_unit_interval {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {L M : ℝ≥0} (hf : LipschitzWith L f) (hg : LipschitzWith M g)
    (hfI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hgI : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith (L + M) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ : dist (f x * g x) (f y * g x) ≤ dist (f x) (f y) := by
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (hgI x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hgI x).2
  have h₂ : dist (f y * g x) (f y * g y) ≤ dist (g x) (g y) := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hfI y).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hfI y).2
  exact (dist_triangle _ (f y * g x) _).trans
    ((add_le_add (h₁.trans (hf.dist_le_mul _ _)) (h₂.trans (hg.dist_le_mul _ _))).trans_eq
      (by simp [add_mul]))

namespace PatchKernel

variable {d : ℕ}

def weight (Φ : PatchKernel d) (f : (Fin d → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : PatchKernel d where
  value x := Φ.value x * f x
  nonneg x := mul_nonneg (Φ.nonneg x) (hI x).1
  le_one x := (mul_le_of_le_one_left (hI x).1 (Φ.le_one x)).trans (hI x).2
  support x hx := Φ.support x (mul_ne_zero_iff.mp hx).1
  lip := Φ.lip + L
  lipschitz := lipschitz_mul_unit_interval Φ.lipschitz hf (fun x => ⟨Φ.nonneg x, Φ.le_one x⟩) hI

@[simp] theorem weight_lip (Φ : PatchKernel d) (f : (Fin d → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (Φ.weight f L hf hI).lip = Φ.lip + L := rfl

@[simp] theorem weight_value (Φ : PatchKernel d) (f : (Fin d → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : Fin d → ℝ) :
    (Φ.weight f L hf hI).value x = Φ.value x * f x := rfl

def weightAlong {m : ℕ} (Φ : PatchKernel d) (Ψ : PatchKernel m)
    (g : (Fin d → ℝ) → Fin m → ℝ) (K : ℝ≥0) (hg : LipschitzWith K g) : PatchKernel d :=
  Φ.weight (fun x => Ψ.value (g x)) (Ψ.lip * K) (Ψ.lipschitz.comp hg)
    (fun x => ⟨Ψ.nonneg (g x), Ψ.le_one (g x)⟩)

@[simp] theorem weightAlong_lip {m : ℕ} (Φ : PatchKernel d) (Ψ : PatchKernel m)
    (g : (Fin d → ℝ) → Fin m → ℝ) (K : ℝ≥0) (hg : LipschitzWith K g) :
    (Φ.weightAlong Ψ g K hg).lip = Φ.lip + Ψ.lip * K := rfl

@[simp] theorem weightAlong_value {m : ℕ} (Φ : PatchKernel d) (Ψ : PatchKernel m)
    (g : (Fin d → ℝ) → Fin m → ℝ) (K : ℝ≥0) (hg : LipschitzWith K g)
    (x : Fin d → ℝ) : (Φ.weightAlong Ψ g K hg).value x = Φ.value x * Ψ.value (g x) := rfl

end PatchKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SitePlateauCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def scalarSupportPlateau (H x : ℝ) : ℂ :=
  normalizedSupportPlateau H (fun _ : Unit => x)

theorem scalarSupportPlateau_norm (H x : ℝ) : ‖scalarSupportPlateau H x‖ ≤ 1 := by
  rw [scalarSupportPlateau, Complex.norm_real,
    Real.norm_of_nonneg (normalizedSupportPlateau_range H _).1]
  exact (normalizedSupportPlateau_range H _).2

theorem scalarSupportPlateau_one {H : ℝ} (hH : 0 ≤ H) {x : ℝ} (hx : |x| ≤ H) :
    scalarSupportPlateau H x = 1 := by
  simp only [scalarSupportPlateau, normalizedSupportPlateau_one hH _ (fun _ => hx), Complex.ofReal_one]

theorem scalarSupportPlateau_support (H x : ℝ) (hx : scalarSupportPlateau H x ≠ 0) :
    |x| < H + 1 / 4 := by
  apply normalizedSupportPlateau_support (fun _ : Unit => x) _ ()
  intro hz
  exact hx (by simp only [scalarSupportPlateau, hz, Complex.ofReal_zero])

theorem scalarSupportPlateau_zero {H x : ℝ} (hx : H + 1 / 4 ≤ |x|) :
    scalarSupportPlateau H x = 0 := by
  by_contra hn
  exact (not_lt_of_ge hx) (scalarSupportPlateau_support H x hn)

theorem scalarSupportPlateau_lipschitz (H : ℝ) : LipschitzWith 4 (scalarSupportPlateau H) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (normalizedSupportPlateau_lipschitz (J := Unit) H).dist_le_mul
    (fun _ => x) (fun _ => y)
  rw [dist_pi_const] at h
  simpa only [scalarSupportPlateau, dist_eq_norm,
    ← Complex.ofReal_sub, Complex.norm_real] using h

theorem scalarSupportPlateau_mul_lipschitz (H : ℝ) (f : ℝ → ℂ) {L : ℝ≥0}
    (hL : LipschitzWith L f) (hf : ∀ x, ‖f x‖ ≤ 1) :
    LipschitzWith (L + 4) (fun x => scalarSupportPlateau H x * f x) := by
  simpa only [one_mul] using lipschitz_mul_of_bounds (scalarSupportPlateau H) f
    (scalarSupportPlateau_lipschitz H) hL (Bf := 1) (Bg := 1)
    (scalarSupportPlateau_norm H) hf

theorem finite_site_cutoff_error {T S : Type*} [Fintype T] [Fintype S]
    (target : ℂ) (c : T → ℂ) (f : T → S → ℂ) (χ : S → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hχ : ∀ s, ‖χ s‖ ≤ 1)
    (hkeep : target ≠ 0 → ∀ s, χ s = 1)
    (he : (∀ s, χ s ≠ 0) → ‖target - ∑ k, c k * ∏ s, f k s‖ ≤ ε) :
    ‖target - ∑ k, c k * ∏ s, χ s * f k s‖ ≤ ε := by
  have hid : (∑ k, c k * ∏ s, χ s * f k s) =
      (∏ s, χ s) * ∑ k, c k * ∏ s, f k s := by
    simp only [Finset.prod_mul_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have ht : (∏ s, χ s) * target = target := by
    by_cases hz : target = 0
    · simp only [hz, mul_zero]
    · simp only [hkeep hz, Finset.prod_const_one, one_mul]
  rw [hid, ← ht, ← mul_sub, norm_mul]
  by_cases hz : ∃ s, χ s = 0
  · obtain ⟨s, hs⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ s) hs, norm_zero, zero_mul]
    exact hε
  · have hp : ‖∏ s, χ s‖ ≤ 1 := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun s _ => hχ s)).trans_eq
        (Finset.prod_const_one)
    exact (mul_le_mul hp (he (fun s hs => hz ⟨s, hs⟩)) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineResidualRecovery
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

def recoveredIntegerLift {d m : ℕ} (M : Fin m → Fin d → ℤ) (c : Fin m → ℤ)
    (k : Fin d → ℤ) : Fin m → ℤ := fun i => c i + ∑ j, M i j * k j

noncomputable def realIntegerMatrix {d m : ℕ} (M : Fin m → Fin d → ℤ)
    (x : Fin d → ℝ) : Fin m → ℝ := fun i => ∑ j, (M i j : ℝ) * x j

noncomputable def recoveredSmallLift {d m : ℕ} (M : Fin m → Fin d → ℤ)
    (a : Fin d → ℝ) (c : Fin m → ℤ) (e : Fin d → ℝ) : Fin m → ℝ :=
  fun i => (∑ j, (M i j : ℝ) * (a j - e j)) - c i

theorem recoveredSmallLift_at_integer {d m : ℕ} (M : Fin m → Fin d → ℤ)
    (a x : Fin d → ℝ) (c : Fin m → ℤ) (k : Fin d → ℤ) :
    recoveredSmallLift M a c (fun j => (k j : ℝ) - (x - a) j) =
      fun i => realIntegerMatrix M x i - (recoveredIntegerLift M c k i : ℝ) := by
  funext i
  simp only [recoveredSmallLift, realIntegerMatrix, recoveredIntegerLift, Pi.sub_apply]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem recoveredSmallLift_lipschitz {d m : ℕ} (M : Fin m → Fin d → ℤ)
    (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) : LipschitzWith K (recoveredSmallLift M a c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
  intro i
  simp only [recoveredSmallLift, Real.dist_eq]
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(M i j : ℝ) * (a j - x j) - (M i j : ℝ) * (a j - y j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(M i j : ℝ)| * dist x y := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq] using dist_le_pi_dist x y j
    _ = (∑ j, |(M i j : ℝ)|) * dist x y := (Finset.sum_mul _ _ _).symm
    _ ≤ K * dist x y := mul_le_mul_of_nonneg_right (hM i) dist_nonneg

noncomputable def recoveredCellKernel {d m : ℕ} (Φ : PatchKernel d) (Ψ : PatchKernel m)
    (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) : PatchKernel d :=
  Φ.weightAlong Ψ (recoveredSmallLift M a c) K (recoveredSmallLift_lipschitz M a c K hM)

@[simp] theorem recoveredCellKernel_lip {d m : ℕ} (Φ : PatchKernel d) (Ψ : PatchKernel m)
    (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) :
    (recoveredCellKernel Φ Ψ M a c K hM).lip = Φ.lip + Ψ.lip * K := rfl

@[simp] theorem recoveredCellKernel_value {d m : ℕ} (Φ : PatchKernel d) (Ψ : PatchKernel m)
    (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (e : Fin d → ℝ) :
    (recoveredCellKernel Φ Ψ M a c K hM).value e = Φ.value e * Ψ.value (recoveredSmallLift M a c e) := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReplacementCellPotential
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem rpow_sub_rpow_ge_tangent {u v θ : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * u ^ (θ - 1) * (u - v) ≤ u ^ θ - v ^ θ := by
  have hratio : (v / u) ^ θ ≤ 1 + θ * (v / u - 1) := by
    have h := rpow_one_add_le_one_add_mul_self
      (s := v / u - 1) (by have := div_nonneg hv hu.le; linarith) hθ0 hθ1
    simpa only [add_sub_cancel] using h
  have hscaled := mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hu.le θ)
  have heq : u ^ θ * (v / u) ^ θ = v ^ θ := by
    rw [Real.div_rpow hv hu.le]
    field_simp
  rw [heq] at hscaled
  rw [Real.rpow_sub_one hu.ne']
  calc
    θ * (u ^ θ / u) * (u - v) =
        u ^ θ - u ^ θ * (1 + θ * (v / u - 1)) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hscaled _

theorem peeling_rpow {u v u₁ b K θ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hK : 0 < K) (hbu : 0 ≤ b * u₁ ∧ b * u₁ ≤ u) (hKu : K * u ≤ u₁)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * K ^ (1 - θ) * b * (u₁ * v) ^ θ ≤
      (u * v) ^ θ - ((u - b * u₁) * v) ^ θ := by
  have hu₁ : 0 < u₁ := (mul_pos hK hu).trans_le hKu
  have hb : 0 ≤ b := by nlinarith [hbu.1]
  have hremaining : 0 ≤ u - b * u₁ := sub_nonneg.mpr hbu.2
  have hratio : K ≤ u₁ / u := (le_div_iff₀ hu).mpr hKu
  have hratioPow := Real.rpow_le_rpow hK.le hratio (sub_nonneg.mpr hθ1)
  have hinv : u ^ (θ - 1) = (u ^ (1 - θ))⁻¹ := by
    rw [show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hu.le]
  have hidentity : (u₁ / u) ^ (1 - θ) * u₁ ^ θ = u ^ (θ - 1) * u₁ := by
    calc
      _ = (u₁ ^ (1 - θ) * u₁ ^ θ) / u ^ (1 - θ) := by
        rw [Real.div_rpow hu₁.le hu.le]
        ring
      _ = u₁ / u ^ (1 - θ) := by
        rw [← Real.rpow_add hu₁, sub_add_cancel, Real.rpow_one]
      _ = _ := by rw [hinv]; ring
  have hpower : K ^ (1 - θ) * u₁ ^ θ ≤ u ^ (θ - 1) * u₁ := by
    rw [← hidentity]
    exact mul_le_mul_of_nonneg_right hratioPow (Real.rpow_nonneg hu₁.le θ)
  have htangent := rpow_sub_rpow_ge_tangent hu hremaining hθ0 hθ1
  calc
    θ * K ^ (1 - θ) * b * (u₁ * v) ^ θ =
        v ^ θ * (θ * b * (K ^ (1 - θ) * u₁ ^ θ)) := by
      rw [Real.mul_rpow hu₁.le hv.le]
      ring
    _ ≤ v ^ θ * (θ * b * (u ^ (θ - 1) * u₁)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpower (mul_nonneg hθ0 hb)) (Real.rpow_nonneg hv.le θ)
    _ = v ^ θ * (θ * u ^ (θ - 1) * (u - (u - b * u₁))) := by ring
    _ ≤ v ^ θ * (u ^ θ - (u - b * u₁) ^ θ) :=
      mul_le_mul_of_nonneg_left htangent (Real.rpow_nonneg hv.le θ)
    _ = _ := by
      rw [Real.mul_rpow hu.le hv.le, Real.mul_rpow hremaining hv.le]
      ring

theorem peeling_quarter {u v u₁ b K : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hK : 0 < K) (hbu : 0 ≤ b * u₁ ∧ b * u₁ ≤ u) (hKu : K * u ≤ u₁) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * b * (u₁ * v) ^ (1 / 4 : ℝ) ≤
      (u * v) ^ (1 / 4 : ℝ) - ((u - b * u₁) * v) ^ (1 / 4 : ℝ) := by
  convert peeling_rpow hu hv hK hbu hKu (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) using 1
  norm_num

theorem sq_deviation_le_sqrt_gap {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    (x - 1) ^ 2 ≤ 2 * (1 + Real.sqrt M) ^ 2 * ((1 + x) / 2 - Real.sqrt x) := by
  have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hsq : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
  have hgap : 0 ≤ (1 + x) / 2 - Real.sqrt x := by
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  have hfac : 2 * (1 + Real.sqrt x) ^ 2 ≤ 2 * (1 + Real.sqrt M) ^ 2 := by
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg M]
  calc
    (x - 1) ^ 2 = 2 * (1 + Real.sqrt x) ^ 2 * ((1 + x) / 2 - Real.sqrt x) := by
      have hid : ((Real.sqrt x) ^ 2 - 1) ^ 2 =
          2 * (1 + Real.sqrt x) ^ 2 * ((1 + (Real.sqrt x) ^ 2) / 2 - Real.sqrt x) := by
        ring
      simpa only [hsx] using hid
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac hgap

theorem sqrt_average_le_of_second_moment {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) {M c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) (hXM : ∀ i, X i ≤ M)
    (hmean : ∑ i, w i * X i ≤ 1)
    (hsecond : 1 + c ≤ ∑ i, w i * (X i) ^ 2) :
    (∑ i, w i * Real.sqrt (X i)) ≤
      1 - c / (2 * (1 + Real.sqrt M) ^ 2) := by
  have hden : 0 < 2 * (1 + Real.sqrt M) ^ 2 := by
    positivity
  have hvariance : c ≤ ∑ i, w i * (X i - 1) ^ 2 := by
    have heq : (∑ i, w i * (X i - 1) ^ 2) =
        (∑ i, w i * (X i) ^ 2) - 2 * (∑ i, w i * X i) + 1 := by
      calc
        _ = ∑ i, (w i * (X i) ^ 2 - 2 * (w i * X i) + w i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hwSum]
    rw [heq]
    linarith
  have hbound : (∑ i, w i * (X i - 1) ^ 2) ≤
      2 * (1 + Real.sqrt M) ^ 2 *
        ((1 + ∑ i, w i * X i) / 2 - ∑ i, w i * Real.sqrt (X i)) := by
    calc
      _ ≤ ∑ i, w i * (2 * (1 + Real.sqrt M) ^ 2 *
          ((1 + X i) / 2 - Real.sqrt (X i))) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (sq_deviation_le_sqrt_gap (hX i) (hXM i)) (hw i)
      _ = _ := by
        have hid : ∀ i, w i * (2 * (1 + Real.sqrt M) ^ 2 *
            ((1 + X i) / 2 - Real.sqrt (X i))) =
            2 * (1 + Real.sqrt M) ^ 2 *
              ((w i + w i * X i) / 2 - w i * Real.sqrt (X i)) := by
          intro i
          ring
        simp_rw [hid]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
          Finset.sum_add_distrib, hwSum]
  have hfinal : c ≤ 2 * (1 + Real.sqrt M) ^ 2 *
      (1 - ∑ i, w i * Real.sqrt (X i)) := by
    have hm : (1 + ∑ i, w i * X i) / 2 - ∑ i, w i * Real.sqrt (X i) ≤
        1 - ∑ i, w i * Real.sqrt (X i) := by linarith
    exact hvariance.trans (hbound.trans (mul_le_mul_of_nonneg_left hm hden.le))
  have hdiv : c / (2 * (1 + Real.sqrt M) ^ 2) ≤
      1 - ∑ i, w i * Real.sqrt (X i) := (div_le_iff₀ hden).mpr (by nlinarith)
  linarith

theorem sqrt_average_sq_le {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1) (hX : ∀ i, 0 ≤ X i) :
    (∑ i, w i * Real.sqrt (X i)) ^ 2 ≤ ∑ i, w i * X i := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i ↦ w i * Real.sqrt (X i)) (f := w) (g := fun i ↦ w i * X i)
    (fun i _ ↦ hw i) (fun i _ ↦ mul_nonneg (hw i) (hX i))
    (fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hX i)]; nlinarith)
  simpa only [hwSum, one_mul] using h

theorem fourth_root_product_average_le {ι : Type*} [Fintype ι]
    (w X Y : ι → ℝ) {M c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) (hXM : ∀ i, X i ≤ M)
    (hmeanX : ∑ i, w i * X i ≤ 1) (hmeanY : ∑ i, w i * Y i ≤ 1)
    (hsecond : 1 + c ≤ ∑ i, w i * (X i) ^ 2) :
    (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ≤
      1 - c / (4 * (1 + Real.sqrt M) ^ 2) := by
  have hroot (i : ι) : (X i * Y i) ^ (1 / 4 : ℝ) =
      Real.sqrt (Real.sqrt (X i * Y i)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg (hX i) (hY i))]
    norm_num
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i ↦ w i * (X i * Y i) ^ (1 / 4 : ℝ))
    (f := fun i ↦ w i * Real.sqrt (X i)) (g := fun i ↦ w i * Real.sqrt (Y i))
    (fun i _ ↦ mul_nonneg (hw i) (Real.sqrt_nonneg _))
    (fun i _ ↦ mul_nonneg (hw i) (Real.sqrt_nonneg _)) (fun i _ ↦ by
      rw [hroot, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul (hX i)]
      exact le_of_eq (by ring))
  have hYsq := sqrt_average_sq_le w Y hw hwSum hY
  have hYmean : (∑ i, w i * Real.sqrt (Y i)) ≤ 1 := by nlinarith
  have hXnonneg : 0 ≤ ∑ i, w i * Real.sqrt (X i) :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hw i) (Real.sqrt_nonneg _))
  have hprod := mul_le_mul_of_nonneg_left hYmean hXnonneg
  simp only [mul_one] at hprod
  have hXmean := sqrt_average_le_of_second_moment w X hw hwSum hX hXM hmeanX hsecond
  have hsq : (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ^ 2 ≤
      1 - c / (2 * (1 + Real.sqrt M) ^ 2) := by
    exact hcs.trans (hprod.trans hXmean)
  have hhalf : c / (4 * (1 + Real.sqrt M) ^ 2) =
      (c / (2 * (1 + Real.sqrt M) ^ 2)) / 2 := by
    rw [div_div]
    congr 1
    ring
  rw [hhalf]
  nlinarith [sq_nonneg ((∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) - 1)]

end Erdos3

end

section

namespace Erdos3

theorem concave_power_drop {p p' β ν c : ℝ} (hp : 0 < p) (hp' : 0 ≤ p')
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hdrop : p' ≤ p - c * p ^ ν) :
    β * c * p ^ (β + ν - 1) ≤ p ^ β - p' ^ β := by
  have htangent := rpow_sub_rpow_ge_tangent hp hp' hβ0 hβ1
  calc
    β * c * p ^ (β + ν - 1) = β * p ^ (β - 1) * (c * p ^ ν) := by
      rw [show β + ν - 1 = (β - 1) + ν by ring, Real.rpow_add hp]
      ring
    _ ≤ β * p ^ (β - 1) * (p - p') :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hβ0 (Real.rpow_nonneg hp.le _))
    _ ≤ _ := htangent

theorem density_invariant_preserved {p p' L L' A C₀ C β ν c : ℝ}
    (hp : 0 < p) (hp' : 0 ≤ p') (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hA : 0 ≤ A)
    (hinvariant : A * p ^ β + C₀ ≤ L)
    (hdrop : p' ≤ p - c * p ^ ν)
    (hlength : L - C * Real.log (2 + p) ≤ L')
    (hpayment : C * Real.log (2 + p) ≤ A * (β * c * p ^ (β + ν - 1))) :
    A * p' ^ β + C₀ ≤ L' := by
  have hpotential := mul_le_mul_of_nonneg_left
    (concave_power_drop hp hp' hβ0 hβ1 hdrop) hA
  nlinarith

theorem no_invariant_of_descent {S : Type*} (P : S → Prop) (potential : S → ℝ)
    (T : ℝ)
    (h_nonneg : ∀ x, P x → 0 ≤ potential x)
    (h_terminal : ∀ x, P x → potential x ≤ T → False)
    (h_step : ∀ x, P x → T < potential x →
      ∃ y, P y ∧ potential y + 1 ≤ potential x) :
    ∀ x, ¬ P x := by
  have h : ∀ n : ℕ, ∀ x, ⌊potential x⌋₊ = n → ¬ P x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hPx
      have hlarge : T < potential x := lt_of_not_ge (h_terminal x hPx)
      obtain ⟨y, hPy, hdec⟩ := h_step x hPx hlarge
      have hfloor := Nat.floor_mono hdec
      rw [Nat.floor_add_one (h_nonneg y hPy), hx] at hfloor
      exact ih ⌊potential y⌋₊ (by omega) y rfl hPy
  intro x
  exact h _ x rfl

end Erdos3

end

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem step_mass_bounds (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0) :
    0 ≤ (C.card : ℝ) / B.card * (𝔼 x ∈ C, f x) ∧
      (C.card : ℝ) / B.card * (𝔼 x ∈ C, f x) ≤ 𝔼 x ∈ B, f x := by
  constructor
  · exact mul_nonneg (by positivity) (Finset.expect_nonneg (fun x _ => hf x))
  · have h := Finset.expect_nonneg (s := B) (fun x _ => remainder_nonneg C f hf x)
    rw [expect_remainder B C f hsupport] at h
    linarith

theorem step_potential_le (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0)
    {v K : ℝ} (hu : 0 < 𝔼 x ∈ B, f x) (hv : 0 < v) (hK : 0 < K)
    (hconc : K * (𝔼 x ∈ B, f x) ≤ 𝔼 x ∈ C, f x) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * ((C.card : ℝ) / B.card) *
        ((𝔼 x ∈ C, f x) * v) ^ (1 / 4 : ℝ) ≤
      ((𝔼 x ∈ B, f x) * v) ^ (1 / 4 : ℝ) -
        ((𝔼 x ∈ B, remainder C f x) * v) ^ (1 / 4 : ℝ) := by
  rw [expect_remainder B C f hsupport]
  exact peeling_quarter hu hv hK (step_mass_bounds B C f hf hsupport) hconc

theorem step_coefficient_le_mass_drop (B C : Finset G) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ B → f x = 0) {K kappa : ℝ}
    (hK : 0 ≤ K) (hactive : kappa ≤ 𝔼 x ∈ B, f x)
    (hconc : K * (𝔼 x ∈ B, f x) ≤ 𝔼 x ∈ C, f x) :
    (K * kappa) * ((C.card : ℝ) / B.card) ≤
      (𝔼 x ∈ B, f x) - 𝔼 x ∈ B, remainder C f x := by
  have hlower := (mul_le_mul_of_nonneg_left hactive hK).trans hconc
  have h := mul_le_mul_of_nonneg_right hlower (show 0 ≤ (C.card : ℝ) / B.card by positivity)
  rw [expect_remainder B C f hsupport]
  nlinarith

end Erdos3.Peeling

end

section

namespace Erdos3

open scoped BigOperators

theorem fourth_root_product_average_le_means {ι : Type*} [Fintype ι]
    (w X Y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) :
    (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ≤
      ((∑ i, w i * X i) * ∑ i, w i * Y i) ^ (1 / 4 : ℝ) := by
  have hroot (i : ι) : (X i * Y i) ^ (1 / 4 : ℝ) =
      Real.sqrt (Real.sqrt (X i * Y i)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (hX i) (hY i))]
    norm_num
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => w i * (X i * Y i) ^ (1 / 4 : ℝ))
    (f := fun i => w i * Real.sqrt (X i)) (g := fun i => w i * Real.sqrt (Y i))
    (fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _))
    (fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _)) (fun i _ => by
      rw [hroot, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul (hX i)]
      exact le_of_eq (by ring))
  have hXs := sqrt_average_sq_le w X hw hwSum hX
  have hYs := sqrt_average_sq_le w Y hw hwSum hY
  have hXm : 0 ≤ ∑ i, w i * X i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hX i))
  have hYm : 0 ≤ ∑ i, w i * Y i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hY i))
  have hprod := mul_le_mul hXs hYs (sq_nonneg _) hXm
  have hfour := pow_le_pow_left₀ (sq_nonneg _) hcs 2
  have hfour' : (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ^ 4 ≤
      (∑ i, w i * X i) * ∑ i, w i * Y i := by
    nlinarith
  have hrootPow : (((∑ i, w i * X i) * ∑ i, w i * Y i) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
      (∑ i, w i * X i) * ∑ i, w i * Y i := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.rpow_inv_natCast_pow (mul_nonneg hXm hYm) (by norm_num : (4 : ℕ) ≠ 0)
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
    (Real.rpow_nonneg (mul_nonneg hXm hYm) (1 / 4 : ℝ))
  rwa [hrootPow]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expect_quarter_product_le (S : Finset ι) (hS : S.Nonempty) (X Y : ι → ℝ)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) {u v : ℝ}
    (hu : (𝔼 i ∈ S, X i) ≤ u) (hv : (𝔼 i ∈ S, Y i) ≤ v) :
    (𝔼 i ∈ S, (X i * Y i) ^ (1 / 4 : ℝ)) ≤ (u * v) ^ (1 / 4 : ℝ) := by
  have h := fourth_root_product_average_le_means (realUniformMass S) X Y
    (realUniformMass_nonneg S) (sum_realUniformMass hS) hX hY
  simp only [sum_uniformMass_mul_eq_expect] at h
  apply h.trans
  apply Real.rpow_le_rpow
  · exact mul_nonneg (Finset.expect_nonneg (fun i _ => hX i)) (Finset.expect_nonneg (fun i _ => hY i))
  · exact mul_le_mul hu hv (Finset.expect_nonneg (fun i _ => hY i))
      ((Finset.expect_nonneg (fun i _ => hX i)).trans hu)
  · norm_num

theorem expect_quarter_product_contraction (S : Finset ι) (hS : S.Nonempty) (X Y : ι → ℝ)
    {M c : ℝ} (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) (hXM : ∀ i, X i ≤ M)
    (hmeanX : (𝔼 i ∈ S, X i) ≤ 1) (hmeanY : (𝔼 i ∈ S, Y i) ≤ 1)
    (hsecond : 1 + c ≤ 𝔼 i ∈ S, X i ^ 2) :
    (𝔼 i ∈ S, (X i * Y i) ^ (1 / 4 : ℝ)) ≤ 1 - c / (4 * (1 + Real.sqrt M) ^ 2) := by
  have h := fourth_root_product_average_le (realUniformMass S) X Y
    (realUniformMass_nonneg S) (sum_realUniformMass hS) hX hY hXM
    (by simpa only [sum_uniformMass_mul_eq_expect] using hmeanX)
    (by simpa only [sum_uniformMass_mul_eq_expect] using hmeanY)
    (by simpa only [sum_uniformMass_mul_eq_expect] using hsecond)
  simpa only [sum_uniformMass_mul_eq_expect] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalized_quarter_potential_contraction
    (S : Finset ι) (hS : S.Nonempty) (U V : ι → ℝ) {u v M c : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i)
    (hmeanU : (𝔼 i ∈ S, U i) ≤ u) (hmeanV : (𝔼 i ∈ S, V i) ≤ v)
    (hcap : ∀ i, U i / u ≤ M)
    (hsecond : 1 + c ≤ 𝔼 i ∈ S, (U i / u) ^ 2) :
    (𝔼 i ∈ S, (U i * V i) ^ (1 / 4 : ℝ)) ≤
      (1 - c / (4 * (1 + Real.sqrt M) ^ 2)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hX : ∀ i, 0 ≤ U i / u := fun i => div_nonneg (hU i) hu.le
  have hY : ∀ i, 0 ≤ V i / v := fun i => div_nonneg (hV i) hv.le
  have hxmean : (𝔼 i ∈ S, U i / u) ≤ 1 := by
    rw [← Finset.expect_div]
    exact (div_le_one hu).mpr hmeanU
  have hymean : (𝔼 i ∈ S, V i / v) ≤ 1 := by
    rw [← Finset.expect_div]
    exact (div_le_one hv).mpr hmeanV
  have h := expect_quarter_product_contraction S hS (fun i => U i / u) (fun i => V i / v)
    hX hY hcap hxmean hymean hsecond
  have hpoint (i : ι) : (U i * V i) ^ (1 / 4 : ℝ) =
      (u * v) ^ (1 / 4 : ℝ) * ((U i / u) * (V i / v)) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (mul_nonneg hu.le hv.le) (mul_nonneg (hX i) (hY i))]
    congr 1
    field_simp
  calc
    _ = (u * v) ^ (1 / 4 : ℝ) *
        (𝔼 i ∈ S, ((U i / u) * (V i / v)) ^ (1 / 4 : ℝ)) := by
      simp_rw [hpoint]
      rw [← Finset.mul_expect]
    _ ≤ (u * v) ^ (1 / 4 : ℝ) * (1 - c / (4 * (1 + Real.sqrt M) ^ 2)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (mul_nonneg hu.le hv.le) _)
    _ = _ := mul_comm _ _

theorem normalized_quarter_potential_contraction_either
    (S : Finset ι) (hS : S.Nonempty) (U V : ι → ℝ) {u v M c : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i)
    (hmeanU : (𝔼 i ∈ S, U i) ≤ u) (hmeanV : (𝔼 i ∈ S, V i) ≤ v)
    (hcapU : ∀ i, U i / u ≤ M) (hcapV : ∀ i, V i / v ≤ M)
    (hsecond : (1 + c ≤ 𝔼 i ∈ S, (U i / u) ^ 2) ∨
      (1 + c ≤ 𝔼 i ∈ S, (V i / v) ^ 2)) :
    (𝔼 i ∈ S, (U i * V i) ^ (1 / 4 : ℝ)) ≤
      (1 - c / (4 * (1 + Real.sqrt M) ^ 2)) * (u * v) ^ (1 / 4 : ℝ) := by
  rcases hsecond with hsecond | hsecond
  · exact normalized_quarter_potential_contraction S hS U V hu hv hU hV hmeanU hmeanV hcapU hsecond
  · simpa only [mul_comm] using
      normalized_quarter_potential_contraction S hS V U hv hu hV hU hmeanV hmeanU hcapV hsecond

theorem quarter_contraction_factor_bounds {M c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    3 / 4 ≤ 1 - c / (4 * (1 + Real.sqrt M) ^ 2) ∧
      1 - c / (4 * (1 + Real.sqrt M) ^ 2) < 1 := by
  have hden : 0 < 4 * (1 + Real.sqrt M) ^ 2 := by positivity
  have hratio : c / (4 * (1 + Real.sqrt M) ^ 2) ≤ 1 / 4 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [Real.sqrt_nonneg M, sq_nonneg (Real.sqrt M)]
  have hpos := div_pos hc hden
  constructor <;> linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem parent_cell_potential_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B L : Finset G) (hB : B.Nonempty) (hL : L.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (𝔼 x ∈ B, 𝔼 y ∈ B, (cellAverage L f x * cellAverage L g y) ^ (1 / 4 : ℝ)) ≤
      ((𝔼 x ∈ B, f x) * (𝔼 y ∈ B, g y)) ^ (1 / 4 : ℝ) := by
  have hfmean := expect_cellAverage_comp_le B L hL f hf hfsupport id Function.injective_id
  have hgmean := expect_cellAverage_comp_le B L hL g hg hgsupport id Function.injective_id
  have h := expect_quarter_product_le (B ×ˢ B) (hB.product hB)
    (fun z => cellAverage L f z.1) (fun z => cellAverage L g z.2)
    (fun z => cellAverage_nonneg L f hf z.1) (fun z => cellAverage_nonneg L g hg z.2)
    (u := 𝔼 x ∈ B, f x) (v := 𝔼 y ∈ B, g y)
    (by simpa only [id_eq, Finset.expect_product, Finset.expect_const hB] using hfmean)
    (by simpa only [id_eq, Finset.expect_product, Finset.expect_const hB] using hgmean)
  simpa only [Finset.expect_product] using h

theorem normalized_cell_cap {a u u₀ c₀ K : ℝ}
    (hu : 0 < u) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlower : c₀ * u ≤ u₀) (hcell : a ≤ K * u) : a / u₀ ≤ K / c₀ := by
  have hu₀ : 0 < u₀ := (mul_pos hc₀ hu).trans_le hlower
  apply (div_le_div_iff₀ hu₀ hc₀).mpr
  nlinarith [mul_le_mul_of_nonneg_left hlower hK,
    mul_le_mul_of_nonneg_right hcell hc₀.le]

theorem small_ratio_quarter_potential_le {a b u v c₀ K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hau : a ≤ c₀ * u) (hbv : b ≤ K * v)
    (hsmall : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    (a * b) ^ (1 / 4 : ℝ) ≤ (u * v) ^ (1 / 4 : ℝ) / 2 := by
  have hab : a * b ≤ (c₀ * K) * (u * v) := by
    nlinarith [mul_le_mul hau hbv hb (mul_nonneg hc₀ hu)]
  calc
    _ ≤ ((c₀ * K) * (u * v)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg ha hb) hab (by norm_num)
    _ = (c₀ * K) ^ (1 / 4 : ℝ) * (u * v) ^ (1 / 4 : ℝ) :=
      Real.mul_rpow (mul_nonneg hc₀ hK) (mul_nonneg hu hv)
    _ ≤ (1 / 2) * (u * v) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (mul_nonneg hu hv) _)
    _ = _ := by ring

theorem combine_matched_potential_contractions {A B Phi rho : ℝ}
    (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1) (hsmall : A ≤ Phi / 2) (htotal : A + B ≤ Phi) :
    A + rho * B ≤ ((1 + rho) / 2) * Phi := by
  nlinarith [mul_le_mul_of_nonneg_left htotal hrho,
    mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr hrho1)]

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def replacementPotential (D Q C : Finset G) (f g : G → ℝ) : ℝ :=
  𝔼 z ∈ Q, ((𝔼 x ∈ D, f x) * cellAverage C g z) ^ (1 / 4 : ℝ)

theorem replacementPotential_nonneg (D Q C : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ replacementPotential D Q C f g := by
  apply Finset.expect_nonneg
  intro z _
  exact Real.rpow_nonneg
    (mul_nonneg (Finset.expect_nonneg (fun x _ => hf x)) (cellAverage_nonneg C g hg z)) _

variable [Fintype G] [DecidableEq G]

theorem replacementPotential_le (D Q C : Finset G) (hQ : Q.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hgsupport : ∀ x, x ∉ Q → g x = 0) :
    replacementPotential D Q C f g ≤
      ((𝔼 x ∈ D, f x) * (𝔼 y ∈ Q, g y)) ^ (1 / 4 : ℝ) := by
  apply expect_quarter_product_le Q hQ (fun _ => 𝔼 x ∈ D, f x) (cellAverage C g)
  · intro _
    exact Finset.expect_nonneg (fun x _ => hf x)
  · exact cellAverage_nonneg C g hg
  · exact (Finset.expect_const hQ _).le
  · exact expect_cellAverage_comp_le Q C hC g hg hgsupport id Function.injective_id

omit [Fintype G] in
theorem replacementPotential_eq_cell_means (D Q C : Finset G) (f g : G → ℝ) :
    replacementPotential D Q C f g =
      𝔼 z ∈ Q, ((𝔼 x ∈ D, f x) *
        (𝔼 y ∈ C.image (fun t => z + t), g y)) ^ (1 / 4 : ℝ) := by
  apply Finset.expect_congr rfl
  intro z _
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  rfl

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalWeightCaps
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem cellAverage_le_shifted (C : Finset G) (f F : G → ℝ) (x : G)
    (hF : ∀ r, F r ≤ f (x + r)) (z : G) :
    cellAverage C F z ≤ cellAverage C f (x + z) := by
  unfold cellAverage
  apply Finset.expect_le_expect
  intro c _
  simpa only [add_assoc] using hF (z + c)

omit [Fintype G] in
theorem translated_slice_le (L : Finset G) (f : G → ℝ) (hf : ∀ r, 0 ≤ f r)
    (x r : G) : Peeling.slice L (fun t => f (x + t)) r ≤ f (x + r) := by
  by_cases hr : r ∈ L <;> simp [Peeling.slice, hr, hf]

omit [Fintype G] in
theorem translated_slice_nonneg (L : Finset G) (f : G → ℝ) (hf : ∀ r, 0 ≤ f r)
    (x r : G) : 0 ≤ Peeling.slice L (fun t => f (x + t)) r := by
  by_cases hr : r ∈ L <;> simp [Peeling.slice, hr, hf]

omit [Fintype G] in
theorem expect_translated_slice (L : Finset G) (f : G → ℝ) (x : G) :
    (𝔼 r ∈ L, Peeling.slice L (fun t => f (x + t)) r) = cellAverage L f x := by
  apply Finset.expect_congr rfl
  intro r hr
  simp only [Peeling.slice, hr, ite_true]

omit [Fintype G] [DecidableEq G] in
theorem normalized_local_cell_cap (C : Finset G) (f F : G → ℝ) (x : G)
    (hF : ∀ r, F r ≤ f (x + r)) {u u₀ c₀ K : ℝ}
    (hu : 0 < u) (hc₀ : 0 < c₀) (hK : 0 ≤ K) (hlower : c₀ * u ≤ u₀)
    (hparent : ∀ z, cellAverage C f z ≤ K * u) (z : G) :
    cellAverage C F z / u₀ ≤ K / c₀ :=
  normalized_cell_cap hu hc₀ hK hlower ((cellAverage_le_shifted C f F x hF z).trans
    (hparent (x + z)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PeelingCost
noncomputable section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

noncomputable def potentialCost (B : Finset G) (v : ℝ) : (G → ℝ) → List (Finset G) → ℝ
  | _, [] => 0
  | f, C :: cs => (C.card : ℝ) / B.card * ((𝔼 x ∈ C, f x) * v) ^ (1 / 4 : ℝ) +
      potentialCost B v (remainder C f) cs

noncomputable def coefficientCost (B : Finset G) (cs : List (Finset G)) : ℝ :=
  (cs.map (fun C => (C.card : ℝ) / B.card)).sum

omit [Fintype G] in
theorem potentialCost_nonneg (B : Finset G) {v : ℝ} (hv : 0 ≤ v)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (cs : List (Finset G)) : 0 ≤ potentialCost B v f cs := by
  induction cs generalizing f with
  | nil => simp [potentialCost]
  | cons C cs ih =>
    exact add_nonneg
      (mul_nonneg (by positivity)
        (Real.rpow_nonneg (mul_nonneg (Finset.expect_nonneg (fun x _ => hf x)) hv) _))
      (ih (remainder C f) (remainder_nonneg C f hf))

theorem Chain.potential_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa v : ℝ}
    {f g : G → ℝ} {cs : List (Finset G)} (h : Chain B Admissible K kappa f g cs)
    (hK : 0 < K) (hkappa : 0 < kappa) (hv : 0 < v) :
    (∀ x, 0 ≤ f x) → (∀ x, x ∉ B → f x = 0) →
      (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * potentialCost B v f cs ≤
        ((𝔼 x ∈ B, f x) * v) ^ (1 / 4 : ℝ) - ((𝔼 x ∈ B, g x) * v) ^ (1 / 4 : ℝ) := by
  induction h with
  | nil f => intro _ _; simp [potentialCost]
  | @step f g cs C hactive _ hconc _ ih =>
    intro hf hsupport
    have hstep := step_potential_le B C f hf hsupport (hkappa.trans_le hactive) hv hK hconc.le
    have htail := ih (remainder_nonneg C f hf) (remainder_supported B C f hsupport)
    simp only [potentialCost]
    nlinarith

theorem Chain.coefficient_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f g : G → ℝ} {cs : List (Finset G)} (h : Chain B Admissible K kappa f g cs)
    (hK : 0 ≤ K) : (∀ x, x ∉ B → f x = 0) →
      (K * kappa) * coefficientCost B cs ≤ (𝔼 x ∈ B, f x) - 𝔼 x ∈ B, g x := by
  induction h with
  | nil f => intro _; simp [coefficientCost]
  | @step f g cs C hactive _ hconc _ ih =>
    intro hsupport
    have hstep := step_coefficient_le_mass_drop B C f hsupport hK hactive hconc.le
    have htail := ih (remainder_supported B C f hsupport)
    simp only [coefficientCost, List.map_cons, List.sum_cons] at htail ⊢
    nlinarith

end Erdos3.Peeling

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteCellRefinement
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def matchedCellSpace (L S : Finset G) : Finset (G × (G × G)) := L ×ˢ (S ×ˢ S)

noncomputable def matchedFirstCell (C : Finset G) (f : G → ℝ) (z : G × (G × G)) : ℝ :=
  cellAverage C f z.1

noncomputable def matchedSecondCell (C : Finset G) (f : G → ℝ) (z : G × (G × G)) : ℝ :=
  cellAverage C f (-z.1 + z.2.1 + z.2.2)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem matchedCellSpace_nonempty {L S : Finset G} (hL : L.Nonempty) (hS : S.Nonempty) :
    (matchedCellSpace L S).Nonempty := hL.product (hS.product hS)

omit [Fintype G] [DecidableEq G] in
theorem expect_matchedFirstCell (L S C : Finset G) (hS : S.Nonempty) (f : G → ℝ) :
    (𝔼 z ∈ matchedCellSpace L S, matchedFirstCell C f z) = 𝔼 r ∈ L, cellAverage C f r := by
  simp only [matchedCellSpace, Finset.expect_product, matchedFirstCell, Finset.expect_const hS]

omit [Fintype G] [DecidableEq G] in
theorem expect_matchedFirstCell_sq (L S C : Finset G) (hS : S.Nonempty) (f : G → ℝ) :
    (𝔼 z ∈ matchedCellSpace L S, matchedFirstCell C f z ^ 2) =
      𝔼 r ∈ L, cellAverage C f r ^ 2 := by
  simp only [matchedCellSpace, Finset.expect_product, matchedFirstCell, Finset.expect_const hS]

theorem mean_matchedFirstCell_le (L S C : Finset G) (hS : S.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0) :
    (𝔼 z ∈ matchedCellSpace L S, matchedFirstCell C f z) ≤ 𝔼 r ∈ L, f r := by
  rw [expect_matchedFirstCell L S C hS]
  exact expect_cellAverage_comp_le L C hC f hf hsupport id Function.injective_id

theorem mean_matchedSecondCell_le (L S C : Finset G) (hS : S.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0) :
    (𝔼 z ∈ matchedCellSpace L S, matchedSecondCell C f z) ≤ 𝔼 r ∈ L, f r := by
  have hpoint (s t : G) : (𝔼 r ∈ L, cellAverage C f (-r + s + t)) ≤ 𝔼 r ∈ L, f r :=
    expect_cellAverage_comp_le L C hC f hf hsupport (fun r => -r + s + t)
      (fun _ _ h => neg_injective (add_right_cancel (add_right_cancel h)))
  have h := Finset.expect_le_expect (fun s (_ : s ∈ S) =>
    Finset.expect_le_expect (fun t (_ : t ∈ S) => hpoint s t))
  simp only [Finset.expect_const hS] at h
  simp only [matchedCellSpace, Finset.expect_product, matchedSecondCell]
  have horder : (𝔼 r ∈ L, 𝔼 s ∈ S, 𝔼 t ∈ S, cellAverage C f (-r + s + t)) =
      𝔼 s ∈ S, 𝔼 t ∈ S, 𝔼 r ∈ L, cellAverage C f (-r + s + t) := by
    rw [Finset.expect_comm L S]
    apply Finset.expect_congr rfl
    intro s _
    exact Finset.expect_comm L S _
  rwa [horder]

theorem matched_cell_potential_le (L S C : Finset G)
    (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hgsupport : ∀ x, x ∉ L → g x = 0) :
    (𝔼 z ∈ matchedCellSpace L S,
      (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
      ((𝔼 r ∈ L, f r) * (𝔼 r ∈ L, g r)) ^ (1 / 4 : ℝ) := by
  exact expect_quarter_product_le (matchedCellSpace L S) (matchedCellSpace_nonempty hL hS)
    (matchedFirstCell C f) (matchedSecondCell C g)
    (fun z => cellAverage_nonneg C f hf z.1)
    (fun z => cellAverage_nonneg C g hg (-z.1 + z.2.1 + z.2.2))
    (mean_matchedFirstCell_le L S C hS hC f hf hfsupport)
    (mean_matchedSecondCell_le L S C hS hC g hg hgsupport)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem expect_outside_reflected_le (L : Finset G) (hsymm : -L = L) (q : G)
    {eta : ℝ} (hTV : (∑ x, |realUniformMass L (x - q) - realUniformMass L x|) ≤ eta) :
    (𝔼 r ∈ L, if -r + q ∈ L then (0 : ℝ) else 1) ≤ eta := by
  let out : G → ℝ := fun x => if x ∈ L then 0 else 1
  have hbound (x : G) : |out x| ≤ 1 := by
    dsimp [out]
    split_ifs <;> norm_num
  have hzero : (𝔼 x ∈ L, out x) = 0 := by
    calc
      _ = 𝔼 _x ∈ L, (0 : ℝ) := Finset.expect_congr rfl (fun x hx => by simp [out, hx])
      _ = 0 := by simp
  have h := abs_expect_add_sub_le L out q hbound
  rw [hzero, sub_zero, one_mul] at h
  change (𝔼 r ∈ L, out (-r + q)) ≤ eta
  rw [expect_neg_add_eq L hsymm out q]
  exact (le_abs_self _).trans (h.trans hTV)

theorem abs_reflected_restriction_le (L : Finset G) (hsymm : -L = L)
    (F : G → G → ℝ) (q : G) {M eta : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hTV : (∑ x, |realUniformMass L (x - q) - realUniformMass L x|) ≤ eta) :
    |(𝔼 r ∈ L, F r (-r + q)) -
      𝔼 r ∈ L, if -r + q ∈ L then F r (-r + q) else 0| ≤ M * eta := by
  rw [← Finset.expect_sub_distrib]
  have hnorm := RCLike.norm_expect_le (K := ℝ) (s := L)
    (f := fun r => F r (-r + q) - if -r + q ∈ L then F r (-r + q) else 0)
  calc
    _ ≤ 𝔼 r ∈ L, |F r (-r + q) - if -r + q ∈ L then F r (-r + q) else 0| := by
      simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ 𝔼 r ∈ L, M * (if -r + q ∈ L then (0 : ℝ) else 1) := by
      apply Finset.expect_le_expect
      intro r _
      by_cases hr : -r + q ∈ L
      · simp only [hr, ite_true, sub_self, abs_zero, mul_zero, le_refl]
      · simpa only [hr, ite_false, sub_zero, mul_one] using hF r (-r + q)
    _ = M * (𝔼 r ∈ L, if -r + q ∈ L then (0 : ℝ) else 1) := (Finset.mul_expect _ _ _).symm
    _ ≤ M * eta := mul_le_mul_of_nonneg_left (expect_outside_reflected_le L hsymm q hTV) hM

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem bilinearIntegral_restrict (A B : Finset G) (a f g : G → ℝ) :
    bilinearIntegral A B a (Peeling.slice A f) (Peeling.slice B g) =
      bilinearIntegral A B a f g := by
  apply Finset.expect_congr rfl
  intro x hx
  apply Finset.expect_congr rfl
  intro y hy
  simp only [Peeling.slice, hx, hy, ite_true]

theorem bilinearIntegral_translate (A B : Finset G) (a f g : G → ℝ) (x₀ y₀ : G) :
    bilinearIntegral (A.image (fun x => x₀ + x)) (B.image (fun y => y₀ + y)) a f g =
      bilinearIntegral A B (fun z => a (x₀ + y₀ + z)) (fun x => f (x₀ + x))
        (fun y => g (y₀ + y)) := by
  unfold bilinearIntegral
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  apply Finset.expect_congr rfl
  intro y _
  have heq : x₀ + x + (y₀ + y) = x₀ + y₀ + (x + y) := by abel
  rw [heq]

theorem replacementIntegral_eq_restricted_cells (D Q C : Finset G) (a f g : G → ℝ) :
    replacementIntegral D Q C a f g =
      𝔼 z ∈ Q, bilinearIntegral D (C.image (fun t => z + t)) a
        (Peeling.slice D f) (Peeling.slice (C.image (fun t => z + t)) g) := by
  rw [replacementIntegral_eq_cells]
  apply Finset.expect_congr rfl
  intro z _
  exact (bilinearIntegral_restrict D (C.image (fun t => z + t)) a f g).symm

theorem replacementIntegral_common_shape (Q C : Finset G) (a f g : G → ℝ) (x₀ : G) :
    replacementIntegral (C.image (fun t => x₀ + t)) Q C a f g =
      𝔼 y₀ ∈ Q, bilinearIntegral C C (fun z => a (x₀ + y₀ + z))
        (fun x => f (x₀ + x)) (fun y => g (y₀ + y)) := by
  rw [replacementIntegral_eq_cells]
  apply Finset.expect_congr rfl
  intro y₀ _
  exact bilinearIntegral_translate C C a f g x₀ y₀

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def matchedPairAverage (L S : Finset G) (F : G → G → ℝ) : ℝ :=
  𝔼 r ∈ L, 𝔼 s ∈ S, 𝔼 t ∈ S, F r (-r + s + t)

theorem matchedPairAverage_eq_space (L S : Finset G) (F : G → G → ℝ) :
    matchedPairAverage L S F =
      𝔼 z ∈ matchedCellSpace L S, F z.1 (-z.1 + z.2.1 + z.2.2) := by
  simp only [matchedPairAverage, matchedCellSpace, Finset.expect_product]

theorem expect_matchedPairAverage {ι : Type*} (I : Finset ι) (L S : Finset G)
    (F : ι → G → G → ℝ) :
    (𝔼 i ∈ I, matchedPairAverage L S (F i)) =
      matchedPairAverage L S (fun x y => 𝔼 i ∈ I, F i x y) := by
  unfold matchedPairAverage
  rw [Finset.expect_comm I L]
  apply Finset.expect_congr rfl
  intro r _
  rw [Finset.expect_comm I S]
  apply Finset.expect_congr rfl
  intro s _
  exact Finset.expect_comm I S _

theorem matchedPairAverage_const (L S : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (b : ℝ) :
    matchedPairAverage L S (fun _ _ => b) = b := by
  simp only [matchedPairAverage, Finset.expect_const hL, Finset.expect_const hS]

theorem abs_matchedPairAverage_sub_le (L S : Finset G) (hL : L.Nonempty) (hS : S.Nonempty)
    (F H : G → G → ℝ) {epsilon : ℝ}
    (hFH : ∀ x y, |F x y - H x y| ≤ epsilon) :
    |matchedPairAverage L S F - matchedPairAverage L S H| ≤ epsilon := by
  unfold matchedPairAverage
  apply abs_expect_sub_expect_le L hL
  intro r _
  apply abs_expect_sub_expect_le S hS
  intro s _
  exact abs_expect_sub_expect_le S hS _ _ (fun t _ => hFH r (-r + s + t))

variable [Fintype G] [DecidableEq G]

theorem abs_matchedPairAverage_shift_sub_le
    (L S : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (F : G → G → ℝ)
    (u v : G) {M etaL etaS : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hLshift : (∑ x, |realUniformMass L (x - u) - realUniformMass L x|) ≤ etaL)
    (hSshift : (∑ x, |realUniformMass S (x - (u + v)) - realUniformMass S x|) ≤ etaS) :
    |matchedPairAverage L S (fun x y => F (x + u) (y + v)) -
      matchedPairAverage L S F| ≤ M * (etaL + etaS) := by
  have horder (H : G → G → ℝ) : matchedPairAverage L S H =
      𝔼 t ∈ S, 𝔼 r ∈ L, 𝔼 s ∈ S, H r (-r + s + t) := by
    unfold matchedPairAverage
    have hin (r : G) : (𝔼 s ∈ S, 𝔼 t ∈ S, H r (-r + s + t)) =
        𝔼 t ∈ S, 𝔼 s ∈ S, H r (-r + s + t) := Finset.expect_comm S S _
    simp_rw [hin]
    exact Finset.expect_comm L S _
  rw [horder, horder]
  apply abs_expect_sub_expect_le S hS
  intro t _
  have h := abs_expect_pair_add_sub_le L S hL hS (fun r s => F r (-r + s + t))
    u (u + v) hM (fun r s => hF r (-r + s + t)) hLshift hSshift
  have heq (r s : G) : -(r + u) + (s + (u + v)) + t = (-r + s + t) + v := by abel
  simpa only [heq] using h

end Erdos3.CellRefinement

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem cellAverage_div (C : Finset G) (f : G → ℝ) (u : ℝ) (x : G) :
    cellAverage C (fun y => f y / u) x = cellAverage C f x / u :=
  (Finset.expect_div C (fun c => f (x + c)) u).symm

theorem matchedSecondCell_second_moment_ge
    (L S C : Finset G) (hL : -L = L) (hS : S.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) {M eta : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ eta) :
    (𝔼 x ∈ L, cellAverage C f x ^ 2) - M ^ 2 * eta ≤
      𝔼 z ∈ matchedCellSpace L S, matchedSecondCell C f z ^ 2 := by
  have hbound (x : G) : |cellAverage C f x ^ 2| ≤ M ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (cellAverage_nonneg C f (fun y => (hf y).1) x)
      (cellAverage_le hC f (fun y => (hf y).2) x) 2
  have hshift (s : G) (hs : s ∈ S) (t : G) (ht : t ∈ S) :
      (𝔼 x ∈ L, cellAverage C f x ^ 2) - M ^ 2 * eta ≤
        𝔼 x ∈ L, cellAverage C f (-x + s + t) ^ 2 := by
    simpa only [add_assoc] using reflected_average_sub_le L hL
      (fun x => cellAverage C f x ^ 2) (s + t) (sq_nonneg M) hbound (hTV s hs t ht)
  have h := Finset.expect_le_expect (fun s (hs : s ∈ S) =>
    Finset.expect_le_expect (fun t (ht : t ∈ S) => hshift s hs t ht))
  simp only [Finset.expect_const hS] at h
  simp only [matchedCellSpace, Finset.expect_product, matchedSecondCell]
  have horder : (𝔼 x ∈ L, 𝔼 s ∈ S, 𝔼 t ∈ S, cellAverage C f (-x + s + t) ^ 2) =
      𝔼 s ∈ S, 𝔼 t ∈ S, 𝔼 x ∈ L, cellAverage C f (-x + s + t) ^ 2 := by
    rw [Finset.expect_comm L S]
    apply Finset.expect_congr rfl
    intro s _
    exact Finset.expect_comm L S _
  rwa [horder]

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def matchedIndependentAverage (L S C : Finset G) (F : G → G → ℝ) : ℝ :=
  𝔼 u ∈ C, 𝔼 v ∈ C, matchedPairAverage L S (fun x y => F (x + u) (y + v))

theorem matchedIndependentAverage_eq_average (L S C : Finset G) (F : G → G → ℝ) :
    matchedIndependentAverage L S C F =
      matchedPairAverage L S (fun x y => 𝔼 u ∈ C, 𝔼 v ∈ C, F (x + u) (y + v)) := by
  unfold matchedIndependentAverage
  simp_rw [expect_matchedPairAverage]

variable [DecidableEq G]

theorem matchedIndependentAverage_eq_cells (L S C : Finset G) (a f g : G → ℝ) :
    matchedIndependentAverage L S C (fun x y => f x * g y * a (x + y)) =
      𝔼 z ∈ matchedCellSpace L S,
        bilinearIntegral (C.image (fun t => z.1 + t))
          (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g := by
  rw [matchedIndependentAverage_eq_average, matchedPairAverage_eq_space]
  apply Finset.expect_congr rfl
  intro z _
  unfold bilinearIntegral
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  apply Finset.expect_congr rfl
  intro u _
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]

theorem matchedIndependentAverage_eq_restricted_cells (L S C : Finset G) (a f g : G → ℝ) :
    matchedIndependentAverage L S C (fun x y => f x * g y * a (x + y)) =
      𝔼 z ∈ matchedCellSpace L S,
        bilinearIntegral (C.image (fun t => z.1 + t))
          (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a
          (Peeling.slice (C.image (fun t => z.1 + t)) f)
          (Peeling.slice (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) g) := by
  rw [matchedIndependentAverage_eq_cells]
  apply Finset.expect_congr rfl
  intro z _
  exact (bilinearIntegral_restrict _ _ a f g).symm

theorem expect_translated_cell (C : Finset G) (f : G → ℝ) (z : G) :
    (𝔼 x ∈ C.image (fun t => z + t), f x) = cellAverage C f z := by
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  rfl

variable [Fintype G]

theorem abs_matchedIndependentAverage_sub_le
    (L S C : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (F : G → G → ℝ) {M etaL etaS : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hLshift : ∀ u ∈ C, (∑ x, |realUniformMass L (x - u) - realUniformMass L x|) ≤ etaL)
    (hSshift : ∀ u ∈ C, ∀ v ∈ C,
      (∑ x, |realUniformMass S (x - (u + v)) - realUniformMass S x|) ≤ etaS) :
    |matchedIndependentAverage L S C F - matchedPairAverage L S F| ≤ M * (etaL + etaS) := by
  calc
    _ = |(𝔼 u ∈ C, 𝔼 v ∈ C, matchedPairAverage L S (fun x y => F (x + u) (y + v))) -
        𝔼 _u ∈ C, 𝔼 _v ∈ C, matchedPairAverage L S F| := by
      rw [Finset.expect_const hC, Finset.expect_const hC]
      rfl
    _ ≤ M * (etaL + etaS) := by
      apply abs_expect_sub_expect_le C hC
      intro u hu
      apply abs_expect_sub_expect_le C hC
      intro v hv
      exact abs_matchedPairAverage_shift_sub_le L S hL hS F u v hM hF
        (hLshift u hu) (hSshift u hu v hv)

theorem matched_independent_cell_potential_le
    (L S C : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hgsupport : ∀ x, x ∉ L → g x = 0) :
    (𝔼 z ∈ matchedCellSpace L S,
      ((𝔼 x ∈ C.image (fun t => z.1 + t), f x) *
        (𝔼 y ∈ C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t), g y)) ^ (1 / 4 : ℝ)) ≤
      ((𝔼 x ∈ L, f x) * (𝔼 x ∈ L, g x)) ^ (1 / 4 : ℝ) := by
  simp_rw [expect_translated_cell]
  exact matched_cell_potential_le L S C hL hS hC f g hf hg hfsupport hgsupport

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G]

noncomputable def matchedIntegral (L S : Finset G) (a f g : G → ℝ) : ℝ :=
  matchedPairAverage L S (fun x y => f x * g y * a (x + y))

theorem matchedIntegral_sum_order (L S : Finset G) (a f g : G → ℝ) :
    matchedIntegral L S a f g =
      𝔼 s ∈ S, 𝔼 t ∈ S, 𝔼 r ∈ L, f r * g (-r + (s + t)) * a (s + t) := by
  unfold matchedIntegral matchedPairAverage
  rw [Finset.expect_comm L S]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm L S]
  apply Finset.expect_congr rfl
  intro t _
  apply Finset.expect_congr rfl
  intro r _
  dsimp only
  have heq : r + (-r + s + t) = s + t := by abel
  rw [heq, add_assoc (-r) s t]

theorem matchedIntegral_div_weights (L S : Finset G) (a f g : G → ℝ) (u v : ℝ) :
    matchedIntegral L S a (fun x => f x / u) (fun y => g y / v) =
      matchedIntegral L S a f g / (u * v) := by
  simp only [matchedIntegral_sum_order]
  have heq (r s t : G) : f r / u * (g (-r + (s + t)) / v) * a (s + t) =
      (f r * g (-r + (s + t)) * a (s + t)) / (u * v) := by ring
  simp_rw [heq, ← Finset.expect_div]

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem matchedIntegral_eq_convolution (L S : Finset G) (a f g : G → ℝ)
    (hfsupport : ∀ x, x ∉ L → f x = 0) :
    matchedIntegral L S a f g =
      𝔼 s ∈ S, 𝔼 t ∈ S, a (s + t) * LocalConvolution.convolution L f g (s + t) := by
  rw [matchedIntegral_sum_order]
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro t _
  have heq (r : G) : -r + (s + t) = (s + t) - r := by abel
  simp_rw [heq]
  rw [← Finset.expect_mul, Peeling.expect_eq_total_div L (fun r => f r * g ((s + t) - r))]
  · unfold LocalConvolution.convolution
    ring
  · intro r hr
    rw [hfsupport r hr, zero_mul]

theorem abs_matchedIntegral_restrict_sub_le
    (L S : Finset G) (hsymm : -L = L) (hS : S.Nonempty) (a f g : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ eta) :
    |matchedIntegral L S a f g - matchedIntegral L S a (Peeling.slice L f) (Peeling.slice L g)| ≤
      M * eta := by
  simp only [matchedIntegral_sum_order]
  apply abs_expect_sub_expect_le S hS
  intro s hs
  apply abs_expect_sub_expect_le S hS
  intro t ht
  have htrunc :
      (𝔼 r ∈ L, Peeling.slice L f r * Peeling.slice L g (-r + (s + t)) * a (s + t)) =
        𝔼 r ∈ L, if -r + (s + t) ∈ L then f r * g (-r + (s + t)) * a (s + t) else 0 := by
    apply Finset.expect_congr rfl
    intro r hr
    by_cases hy : -r + (s + t) ∈ L <;> simp [Peeling.slice, hr, hy]
  rw [htrunc]
  exact abs_reflected_restriction_le L hsymm (fun r y => f r * g y * a (s + t)) (s + t)
    hM (fun r y => abs_unit_weighted_mul_le (hf r) (hg y) (ha (s + t))) (hTV s hs t ht)

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem matched_flat_integral_le (L S : Finset G) (A B f g : G → ℝ)
    {q : ℕ} (hq : 0 < q) {epsilon delta W M eta : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ W) (hB : ∀ x, 0 ≤ B x ∧ B x ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmass : (∑ x, f x) / (L.card : ℝ) = 1)
    (hflat : LocalConvolution.sumLp S (fun x => LocalConvolution.convolution L f g x - 1) q ≤ delta)
    (hmean : (𝔼 s ∈ S, 𝔼 t ∈ S, (A (s + t) - B (s + t))) ≤ eta) :
    matchedIntegral L S (fun x => A x - (1 + epsilon) * B x) f g ≤
      (1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q := by
  have h := flat_weighted_average_le (S ×ˢ S)
    (fun z => A (z.1 + z.2)) (fun z => B (z.1 + z.2))
    (fun z => LocalConvolution.convolution L f g (z.1 + z.2)) hq
    hW hM hepsilon hdelta hdelta2 hcoeff (fun z _ => hA _) (fun z _ => hB _)
    (fun z _ => ⟨LocalConvolution.convolution_nonneg L f g hf (fun x => (hg x).1) _,
      LocalConvolution.convolution_le_of_mass L f g hf (fun x => (hg x).2) hfmass _⟩)
    hflat (by simpa only [Finset.expect_product] using hmean)
  rw [matchedIntegral_eq_convolution L S _ f g hfsupport]
  simpa only [Finset.expect_product] using h

theorem matched_flat_integral_le_normalized (L S : Finset G) (A B f g : G → ℝ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {q : ℕ} (hq : 0 < q)
    {epsilon delta W M eta : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ W) (hB : ∀ x, 0 ≤ B x ∧ B x ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hgcap : ∀ x, g x / v ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmean : (𝔼 x ∈ L, f x) = u)
    (hflat : LocalConvolution.sumLp S
      (fun x => LocalConvolution.convolution L (fun y => f y / u) (fun y => g y / v) x - 1) q ≤ delta)
    (hmean : (𝔼 s ∈ S, 𝔼 t ∈ S, (A (s + t) - B (s + t))) ≤ eta) :
    matchedIntegral L S (fun x => A x - (1 + epsilon) * B x) f g ≤
      (u * v) * ((1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q) := by
  have hnorm := LocalConvolution.normalized_mass_one L f hfsupport hu hfmean
  have h := matched_flat_integral_le L S A B (fun x => f x / u) (fun x => g x / v)
    hq hW hM hepsilon hdelta hdelta2 hcoeff hA hB
    (fun x => div_nonneg (hf x) hu.le) (fun x => ⟨div_nonneg (hg x) hv.le, hgcap x⟩)
    (fun x hx => by rw [hfsupport x hx, zero_div]) hnorm hflat hmean
  rw [matchedIntegral_div_weights] at h
  simpa only [mul_comm] using (div_le_iff₀ (mul_pos hu hv)).mp h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G]

noncomputable def parentMatchedAverage (A B L S : Finset G) (F : G → G → ℝ) : ℝ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, matchedPairAverage L S (fun r q => F (x + r) (y + q))

theorem parentMatchedAverage_eq_average (A B L S : Finset G) (F : G → G → ℝ) :
    parentMatchedAverage A B L S F =
      matchedPairAverage L S (fun r q => 𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + q)) := by
  unfold parentMatchedAverage
  simp_rw [expect_matchedPairAverage]

theorem parentMatchedAverage_eq_integrals (A B L S : Finset G) (a f g : G → ℝ) :
    parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y)) =
      𝔼 x ∈ A, 𝔼 y ∈ B, matchedIntegral L S (fun z => a (x + y + z))
        (fun r => f (x + r)) (fun q => g (y + q)) := by
  unfold parentMatchedAverage
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  unfold matchedIntegral
  apply congrArg (matchedPairAverage L S)
  funext r q
  dsimp only
  rw [show (x + r) + (y + q) = x + y + (r + q) by abel]

variable [DecidableEq G]

noncomputable def parentTruncatedIntegral (A B L S : Finset G) (a f g : G → ℝ) : ℝ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, matchedIntegral L S (fun z => a (x + y + z))
    (Peeling.slice L (fun r => f (x + r))) (Peeling.slice L (fun q => g (y + q)))

variable [Fintype G]

theorem abs_parentMatchedAverage_sub_le
    (A B L S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
    (F : G → G → ℝ) {M etaA etaB : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hAshift : ∀ r ∈ L, (∑ x, |realUniformMass A (x - r) - realUniformMass A x|) ≤ etaA)
    (hBshift : ∀ r ∈ L, ∀ s ∈ S, ∀ t ∈ S,
      (∑ y, |realUniformMass B (y - (-r + s + t)) - realUniformMass B y|) ≤ etaB) :
    |parentMatchedAverage A B L S F - 𝔼 x ∈ A, 𝔼 y ∈ B, F x y| ≤ M * (etaA + etaB) := by
  rw [parentMatchedAverage_eq_average]
  calc
    _ = |matchedPairAverage L S (fun r q => 𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + q)) -
        matchedPairAverage L S (fun _ _ => 𝔼 x ∈ A, 𝔼 y ∈ B, F x y)| := by
      rw [matchedPairAverage_const L S hL hS]
    _ ≤ M * (etaA + etaB) := by
      unfold matchedPairAverage
      apply abs_expect_sub_expect_le L hL
      intro r hr
      apply abs_expect_sub_expect_le S hS
      intro s hs
      apply abs_expect_sub_expect_le S hS
      intro t ht
      exact abs_expect_pair_add_sub_le A B hA hB F r (-r + s + t) hM hF
        (hAshift r hr) (hBshift r hr s hs t ht)

theorem abs_parentMatchedAverage_sub_truncated_le
    (A B L S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hsymm : -L = L) (hS : S.Nonempty)
    (a f g : G → ℝ) {M etaL : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ etaL) :
    |parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y)) -
      parentTruncatedIntegral A B L S a f g| ≤ M * etaL := by
  rw [parentMatchedAverage_eq_integrals]
  unfold parentTruncatedIntegral
  apply abs_expect_sub_expect_le A hA
  intro x _
  apply abs_expect_sub_expect_le B hB
  intro y _
  exact abs_matchedIntegral_restrict_sub_le L S hsymm hS _ _ _ hM
    (fun z => ha (x + y + z)) (fun r => hf (x + r)) (fun q => hg (y + q)) hTV

theorem parent_integral_truncated_comparison
    (A B L S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
    (hsymm : -L = L) (a f g : G → ℝ) {M etaA etaB etaL : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hAshift : ∀ r ∈ L, (∑ x, |realUniformMass A (x - r) - realUniformMass A x|) ≤ etaA)
    (hBshift : ∀ r ∈ L, ∀ s ∈ S, ∀ t ∈ S,
      (∑ y, |realUniformMass B (y - (-r + s + t)) - realUniformMass B y|) ≤ etaB)
    (hLshift : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ etaL) :
    |bilinearIntegral A B a f g - parentTruncatedIntegral A B L S a f g| ≤
      M * (etaA + etaB + etaL) := by
  have hfirst := abs_parentMatchedAverage_sub_le A B L S hA hB hL hS
    (fun x y => f x * g y * a (x + y)) hM
    (fun x y => abs_unit_weighted_mul_le (hf x) (hg y) (ha (x + y))) hAshift hBshift
  have hsecond := abs_parentMatchedAverage_sub_truncated_le A B L S hA hB hsymm hS a f g
    hM ha hf hg hLshift
  calc
    _ ≤ |bilinearIntegral A B a f g -
          parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y))| +
        |parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y)) -
          parentTruncatedIntegral A B L S a f g| := abs_sub_le _ _ _
    _ ≤ M * (etaA + etaB) + M * etaL :=
      add_le_add (by simpa only [bilinearIntegral, abs_sub_comm] using hfirst) hsecond
    _ = _ := by ring

theorem parentTruncatedIntegral_eq_convolution (A B L S : Finset G) (a f g : G → ℝ) :
    parentTruncatedIntegral A B L S a f g =
      𝔼 x ∈ A, 𝔼 y ∈ B, 𝔼 s ∈ S, 𝔼 t ∈ S, a (x + y + (s + t)) *
        LocalConvolution.convolution L (Peeling.slice L (fun r => f (x + r)))
          (Peeling.slice L (fun q => g (y + q))) (s + t) := by
  unfold parentTruncatedIntegral
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  exact matchedIntegral_eq_convolution L S _ _ _ (fun r hr => by simp [Peeling.slice, hr])

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def centerSlice (L : Finset G) (f : G → ℝ) (x : G) : G → ℝ :=
  Peeling.slice L (fun r => f (x + r))

theorem centerSlice_bounds (L : Finset G) (f : G → ℝ)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (x r : G) :
    0 ≤ centerSlice L f x r ∧ centerSlice L f x r ≤ 1 := by
  exact ⟨translated_slice_nonneg L f (fun t => (hf t).1) x r,
    (translated_slice_le L f (fun t => (hf t).1) x r).trans (hf (x + r)).2⟩

theorem centerSlice_supported (L : Finset G) (f : G → ℝ) (x : G) :
    ∀ r, r ∉ L → centerSlice L f x r = 0 := by
  intro r hr
  simp only [centerSlice, Peeling.slice, hr, ite_false]

theorem centerSlice_mean (L : Finset G) (f : G → ℝ) (x : G) :
    (𝔼 r ∈ L, centerSlice L f x r) = cellAverage L f x :=
  expect_translated_slice L f x

theorem centerSlice_normalized_cap (L : Finset G) (f : G → ℝ)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (x : G) {U c₀ M : ℝ}
    (hU : 0 < U) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hcap : 1 ≤ M * (c₀ * U)) (hlower : c₀ * U ≤ cellAverage L f x) (r : G) :
    centerSlice L f x r / cellAverage L f x ≤ M := by
  have hmean : 0 < cellAverage L f x := (mul_pos hc₀ hU).trans_le hlower
  apply (div_le_iff₀ hmean).mpr
  exact (centerSlice_bounds L f hf x r).2.trans
    (hcap.trans (mul_le_mul_of_nonneg_left hlower hM))

noncomputable def centerPotential (L : Finset G) (f g : G → ℝ) (z : G × G) : ℝ :=
  (cellAverage L f z.1 * cellAverage L g z.2) ^ (1 / 4 : ℝ)

noncomputable def centerMatchedIntegral (L S : Finset G) (a f g : G → ℝ) (z : G × G) : ℝ :=
  matchedIntegral L S (fun r => a (z.1 + z.2 + r)) (centerSlice L f z.1) (centerSlice L g z.2)

noncomputable def centerChildIntegral (L S : Finset G) (a f g : G → ℝ)
    (z : G × G) (C : Finset G) : ℝ :=
  𝔼 t ∈ matchedCellSpace L S,
    bilinearIntegral (C.image (fun r => t.1 + r))
      (C.image (fun r => (-t.1 + t.2.1 + t.2.2) + r))
      (fun r => a (z.1 + z.2 + r)) (centerSlice L f z.1) (centerSlice L g z.2)

noncomputable def centerChildPotential (L S : Finset G) (f g : G → ℝ)
    (z : G × G) (C : Finset G) : ℝ :=
  𝔼 t ∈ matchedCellSpace L S,
    (matchedFirstCell C (centerSlice L f z.1) t *
      matchedSecondCell C (centerSlice L g z.2) t) ^ (1 / 4 : ℝ)

theorem centerMatchedIntegral_mean (B L S : Finset G) (a f g : G → ℝ) :
    (𝔼 z ∈ B ×ˢ B, centerMatchedIntegral L S a f g z) =
      parentTruncatedIntegral B B L S a f g := by
  rw [Finset.expect_product]
  rfl

omit [DecidableEq G] in
theorem centerPotential_nonneg (L : Finset G) (f g : G → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r) (z : G × G) :
    0 ≤ centerPotential L f g z :=
  Real.rpow_nonneg (mul_nonneg (cellAverage_nonneg L f hf z.1) (cellAverage_nonneg L g hg z.2)) _

variable [Fintype G]

theorem centerPotential_mean_le (B L : Finset G) (hB : B.Nonempty) (hL : L.Nonempty)
    (f g : G → ℝ) (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hfsupport : ∀ r, r ∉ B → f r = 0) (hgsupport : ∀ r, r ∉ B → g r = 0) :
    (𝔼 z ∈ B ×ˢ B, centerPotential L f g z) ≤
      ((𝔼 r ∈ B, f r) * (𝔼 r ∈ B, g r)) ^ (1 / 4 : ℝ) := by
  simpa only [Finset.expect_product, centerPotential] using
    parent_cell_potential_le B L hB hL f g hf hg hfsupport hgsupport

theorem centerChildPotential_le (L S C : Finset G)
    (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (z : G × G) : centerChildPotential L S f g z C ≤ centerPotential L f g z := by
  have h := matched_cell_potential_le L S C hL hS hC (centerSlice L f z.1) (centerSlice L g z.2)
    (fun r => (centerSlice_bounds L f hf z.1 r).1) (fun r => (centerSlice_bounds L g hg z.2 r).1)
    (centerSlice_supported L f z.1) (centerSlice_supported L g z.2)
  simpa only [centerChildPotential, centerPotential, centerSlice_mean] using h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem bilinearIntegral_translated_centerSlices (C : Finset G) (a f g : G → ℝ) (x y : G) :
    bilinearIntegral (C.image (fun r => x + r)) (C.image (fun r => y + r)) a f g =
      bilinearIntegral C C (fun r => a (x + y + r)) (centerSlice C f x) (centerSlice C g y) := by
  rw [bilinearIntegral_translate]
  exact (bilinearIntegral_restrict C C (fun r => a (x + y + r))
    (fun r => f (x + r)) (fun r => g (y + r))).symm

theorem centerChildIntegral_eq_rebased (L S C : Finset G) (a f g : G → ℝ) (z : G × G) :
    centerChildIntegral L S a f g z C =
      𝔼 t ∈ matchedCellSpace L S,
        bilinearIntegral C C (fun r => a (z.1 + z.2 + (t.2.1 + t.2.2) + r))
          (centerSlice C (centerSlice L f z.1) t.1)
          (centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2)) := by
  unfold centerChildIntegral
  apply Finset.expect_congr rfl
  intro t _
  rw [bilinearIntegral_translated_centerSlices]
  congr 1
  funext r
  congr 1
  abel

theorem centerChildPotential_eq_rebased (L S C : Finset G) (f g : G → ℝ) (z : G × G) :
    centerChildPotential L S f g z C =
      𝔼 t ∈ matchedCellSpace L S,
        ((𝔼 r ∈ C, centerSlice C (centerSlice L f z.1) t.1 r) *
          (𝔼 r ∈ C, centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2) r)) ^ (1 / 4 : ℝ) := by
  simp only [centerSlice_mean, centerChildPotential, matchedFirstCell, matchedSecondCell]

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

def CellBilinearBound (C : Finset G) (a : G → ℝ) (T : ℝ) : Prop :=
  ∀ origin : G, ∀ f g : G → ℝ,
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
    (∀ x, x ∉ C → f x = 0) → (∀ x, x ∉ C → g x = 0) →
    bilinearIntegral C C (fun x => a (origin + x)) f g ≤
      T * ((𝔼 x ∈ C, f x) * (𝔼 x ∈ C, g x)) ^ (1 / 4 : ℝ)

theorem CellBilinearBound.mono {C : Finset G} {a : G → ℝ} {T U : ℝ}
    (h : CellBilinearBound C a T) (hTU : T ≤ U) : CellBilinearBound C a U := by
  intro origin f g hf hg hfs hgs
  exact (h origin f g hf hg hfs hgs).trans (mul_le_mul_of_nonneg_right hTU
    (Real.rpow_nonneg (mul_nonneg (Finset.expect_nonneg (fun x _ => (hf x).1))
      (Finset.expect_nonneg (fun x _ => (hg x).1))) _))

theorem cellBilinearBound_of_upper (C : Finset G) (hC : C.Nonempty)
    (a : G → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x, a x ≤ M) :
    CellBilinearBound C a M := by
  intro origin f g hf hg _ _
  have hu : 0 ≤ 𝔼 x ∈ C, f x := Finset.expect_nonneg (fun x _ => (hf x).1)
  have hv : 0 ≤ 𝔼 x ∈ C, g x := Finset.expect_nonneg (fun x _ => (hg x).1)
  have hu1 : (𝔼 x ∈ C, f x) ≤ 1 :=
    (Finset.expect_le_expect (fun x (_ : x ∈ C) => (hf x).2)).trans_eq (Finset.expect_const hC 1)
  have hv1 : (𝔼 x ∈ C, g x) ≤ 1 :=
    (Finset.expect_le_expect (fun x (_ : x ∈ C) => (hg x).2)).trans_eq (Finset.expect_const hC 1)
  have hprod : (𝔼 x ∈ C, f x) * (𝔼 x ∈ C, g x) ≤ 1 := by nlinarith
  have hpower := Real.self_le_rpow_of_le_one (mul_nonneg hu hv) hprod (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h := bilinearIntegral_le C C (fun x => a (origin + x)) f g
    (fun x => ha (origin + x)) (fun x => (hf x).1) (fun x => (hg x).1)
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpower hM)

variable [DecidableEq G]

theorem translated_integral_le_of_cellBilinearBound
    (C : Finset G) (a f g : G → ℝ) (origin x y : G) {T : ℝ}
    (hbound : CellBilinearBound C a T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    bilinearIntegral (C.image (fun r => x + r)) (C.image (fun r => y + r))
        (fun r => a (origin + r)) f g ≤
      T * (cellAverage C f x * cellAverage C g y) ^ (1 / 4 : ℝ) := by
  rw [bilinearIntegral_translated_centerSlices]
  have h := hbound (origin + (x + y)) (centerSlice C f x) (centerSlice C g y)
    (centerSlice_bounds C f hf x) (centerSlice_bounds C g hg y)
    (centerSlice_supported C f x) (centerSlice_supported C g y)
  simpa only [centerSlice_mean, add_assoc] using h

theorem centerChildIntegral_le_of_cellBilinearBound
    (L S C : Finset G) (a f g : G → ℝ) (origin : G) (z : G × G) {T : ℝ}
    (hbound : CellBilinearBound C a T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    centerChildIntegral L S (fun r => a (origin + r)) f g z C ≤
      T * centerChildPotential L S f g z C := by
  rw [centerChildIntegral_eq_rebased, centerChildPotential_eq_rebased]
  calc
    _ ≤ 𝔼 t ∈ matchedCellSpace L S,
        T * ((𝔼 r ∈ C, centerSlice C (centerSlice L f z.1) t.1 r) *
          (𝔼 r ∈ C, centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2) r)) ^ (1 / 4 : ℝ) := by
      apply Finset.expect_le_expect
      intro t _
      have h := hbound (origin + (z.1 + z.2 + (t.2.1 + t.2.2)))
        (centerSlice C (centerSlice L f z.1) t.1)
        (centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2))
        (centerSlice_bounds C _ (centerSlice_bounds L f hf z.1) t.1)
        (centerSlice_bounds C _ (centerSlice_bounds L g hg z.2) (-t.1 + t.2.1 + t.2.2))
        (centerSlice_supported C _ t.1)
        (centerSlice_supported C _ (-t.1 + t.2.1 + t.2.2))
      simpa only [add_assoc] using h
    _ = _ := (Finset.mul_expect _ _ T).symm

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] {I : Type*}

theorem finite_cell_refinement (carrier : I → Finset G) (family : ℕ → I → Prop)
    (a : G → ℝ) (n : ℕ) {W rho error : ℝ}
    (hW : 0 ≤ W) (hrho : 0 ≤ rho) (hrho1 : rho < 1) (herror : 0 ≤ error)
    (ha : ∀ r, a r ≤ W)
    (hnonempty : ∀ j C, family j C → (carrier C).Nonempty)
    (hstep : ∀ j, j < n → ∀ T : ℝ, 0 ≤ T →
      (∀ C, family (j + 1) C → CellBilinearBound (carrier C) a T) →
      ∀ C, family j C → CellBilinearBound (carrier C) a (rho * T + error)) :
    ∀ C, family 0 C →
      CellBilinearBound (carrier C) a (rho ^ n * W + error / (1 - rho)) := by
  have hgap : 0 < 1 - rho := by linarith
  have herr : 0 ≤ error / (1 - rho) := div_nonneg herror hgap.le
  have aux : ∀ k j : ℕ, j + k ≤ n → ∀ C, family j C →
      CellBilinearBound (carrier C) a (rho ^ k * W + error / (1 - rho)) := by
    intro k
    induction k with
    | zero =>
      intro j _ C hC
      apply (cellBilinearBound_of_upper (carrier C) (hnonempty j C hC) a hW ha).mono
      simpa only [pow_zero, one_mul] using le_add_of_nonneg_right herr
    | succ k ih =>
      intro j hj C hC
      have hT : 0 ≤ rho ^ k * W + error / (1 - rho) :=
        add_nonneg (mul_nonneg (pow_nonneg hrho _) hW) herr
      have h := hstep j (by omega) _ hT
        (fun D hD => ih (j + 1) (by omega) D hD) C hC
      apply h.mono
      apply le_of_eq
      rw [pow_succ]
      field_simp
      ring
  exact aux n 0 (by omega)

theorem refinement_coefficient_le {rho W error Q R : ℝ} {n : ℕ}
    (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q)
    (hdepth : Q + R ≤ (1 - rho) * n)
    (herror : error ≤ (1 - rho) * Real.exp (-R)) :
    rho ^ n * W + error / (1 - rho) ≤ 2 * Real.exp (-R) := by
  have hgap : 0 < 1 - rho := by linarith
  have hrhoExp : rho ≤ Real.exp (-(1 - rho)) := by
    linarith [Real.add_one_le_exp (-(1 - rho))]
  have hdecay : rho ^ n * W ≤ Real.exp (-R) := by
    calc
      _ ≤ (Real.exp (-(1 - rho))) ^ n * Real.exp Q :=
        mul_le_mul (pow_le_pow_left₀ hrho hrhoExp _) hWcap hW (by positivity)
      _ = Real.exp ((n : ℝ) * (-(1 - rho)) + Q) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hnoise : error / (1 - rho) ≤ Real.exp (-R) :=
    (div_le_iff₀ hgap).mpr (by simpa only [mul_comm] using herror)
  linarith

theorem exists_refinement_depth {rho Q R : ℝ}
    (hrho1 : rho < 1) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    ∃ n : ℕ, Q + R ≤ (1 - rho) * n ∧ (n : ℝ) ≤ (Q + R) / (1 - rho) + 1 := by
  have hgap : 0 < 1 - rho := by linarith
  have hnonneg : 0 ≤ (Q + R) / (1 - rho) := div_nonneg (add_nonneg hQ hR) hgap.le
  refine ⟨⌈(Q + R) / (1 - rho)⌉₊, ?_, (Nat.ceil_lt_add_one hnonneg).le⟩
  have h := Nat.le_ceil ((Q + R) / (1 - rho))
  exact (div_le_iff₀ hgap).mp h |>.trans_eq (mul_comm _ _)

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PeelingReplacementPotential
noncomputable section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem potentialCost_zero (B : Finset G) (f : G → ℝ) (cs : List (Finset G)) :
    potentialCost B 0 f cs = 0 := by
  induction cs generalizing f with
  | nil => rfl
  | cons C cs ih =>
    simp only [potentialCost, mul_zero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_add]
    exact ih (remainder C f)

theorem Chain.potential_budget_nonneg {B : Finset G} {Admissible : Finset G → Prop}
    {K kappa v : ℝ} {f g : G → ℝ} {cs : List (Finset G)}
    (h : Chain B Admissible K kappa f g cs) (hK : 0 < K) (hkappa : 0 < kappa) (hv : 0 ≤ v)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * potentialCost B v f cs ≤
      ((𝔼 x ∈ B, f x) * v) ^ (1 / 4 : ℝ) - ((𝔼 x ∈ B, g x) * v) ^ (1 / 4 : ℝ) := by
  rcases hv.eq_or_lt with hv | hv
  · subst v
    simp only [potentialCost_zero, mul_zero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), sub_self, le_refl]
  · exact h.potential_budget hK hkappa hv hf hsupport

theorem pair_potential_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
        (potentialCost B (𝔼 x ∈ B, g x) f cs + potentialCost B (𝔼 x ∈ B, f' x) g ds) ≤
      ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) -
        ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) := by
  have h₁ := hF.potential_budget_nonneg hK hkappa (Finset.expect_nonneg (s := B) (fun x _ => hg x)) hf hfsupport
  have h₂ := hG.potential_budget_nonneg hK hkappa
    (Finset.expect_nonneg (s := B) (fun x _ => (hF.bounds hf x).1)) hg hgsupport
  have h₂' : (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * potentialCost B (𝔼 x ∈ B, f' x) g ds ≤
      ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) -
        ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) := by
    simpa only [mul_comm] using h₂
  nlinarith

theorem pair_coefficient_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 ≤ K) (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (K * kappa) * (coefficientCost B cs + coefficientCost B ds) ≤
      ((𝔼 x ∈ B, f x) - 𝔼 x ∈ B, f' x) + ((𝔼 x ∈ B, g x) - 𝔼 x ∈ B, g' x) := by
  have h₁ := hF.coefficient_budget hK hfsupport
  have h₂ := hG.coefficient_budget hK hgsupport
  nlinarith

end Erdos3.Peeling

end

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem coefficientCost_nonneg (B : Finset G) (cs : List (Finset G)) :
    0 ≤ coefficientCost B cs := by
  induction cs with
  | nil => simp [coefficientCost]
  | cons C cs ih =>
    simp only [coefficientCost, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (by positivity) ih

theorem pair_coefficientCost_le {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    coefficientCost B cs + coefficientCost B ds ≤
      ((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa) := by
  have h := pair_coefficient_budget hF hG hK.le hfsupport hgsupport
  have hf' := Finset.expect_nonneg (s := B) (fun x _ => (hF.bounds hf x).1)
  have hg' := Finset.expect_nonneg (s := B) (fun x _ => (hG.bounds hg x).1)
  apply (le_div_iff₀ (mul_pos hK hkappa)).mpr
  nlinarith

theorem weighted_pair_error_le {B : Finset G} {Admissible : Finset G → Prop} {K kappa epsilon : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hepsilon : 0 ≤ epsilon)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    epsilon * (coefficientCost B cs + coefficientCost B ds) ≤
      epsilon * (((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa)) :=
  mul_le_mul_of_nonneg_left (pair_coefficientCost_le hF hG hK hkappa hf hg hfsupport hgsupport) hepsilon

theorem contraction_after_peeling {P remainder initial a rho : ℝ}
    (hP : 0 ≤ P) (ha : 2 ≤ a) (hrho : 1 / 2 ≤ rho)
    (hbudget : a * P + remainder ≤ initial) :
    P + rho * remainder ≤ rho * initial := by
  have hrho0 : 0 ≤ rho := by linarith
  have hprod : 1 ≤ rho * a := by
    have h := mul_le_mul hrho ha (by norm_num : (0 : ℝ) ≤ 2) hrho0
    norm_num at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_right hprod hP,
    mul_le_mul_of_nonneg_left hbudget hrho0]

end Erdos3.Peeling

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def replacementPotentialSum (A Q : Finset G) (shape : Finset G → Finset G)
    (g : G → ℝ) : (G → ℝ) → List (Finset G) → ℝ
  | _, [] => 0
  | f, D :: ds => (D.card : ℝ) / A.card * replacementPotential D Q (shape D) f g +
      replacementPotentialSum A Q shape g (Peeling.remainder D f) ds

theorem replacementPotentialSum_nonneg (A Q : Finset G) (shape : Finset G → Finset G)
    (g : G → ℝ) (hg : ∀ x, 0 ≤ g x) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ds : List (Finset G)) : 0 ≤ replacementPotentialSum A Q shape g f ds := by
  induction ds generalizing f with
  | nil => simp [replacementPotentialSum]
  | cons D ds ih =>
    exact add_nonneg (mul_nonneg (by positivity) (replacementPotential_nonneg D Q (shape D) f g hf hg))
      (ih (Peeling.remainder D f) (Peeling.remainder_nonneg D f hf))

variable [Fintype G]

theorem replacementPotentialSum_le_cost (A Q : Finset G) (hQ : Q.Nonempty)
    (shape : Finset G → Finset G) (g : G → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hgsupport : ∀ x, x ∉ Q → g x = 0) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ds : List (Finset G)) (hshape : ∀ D ∈ ds, (shape D).Nonempty) :
    replacementPotentialSum A Q shape g f ds ≤ Peeling.potentialCost A (𝔼 y ∈ Q, g y) f ds := by
  induction ds generalizing f with
  | nil => simp [replacementPotentialSum, Peeling.potentialCost]
  | cons D ds ih =>
    simp only [replacementPotentialSum, Peeling.potentialCost]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (replacementPotential_le D Q (shape D) hQ (hshape D (List.mem_cons_self)) f g hf hg hgsupport)
        (by positivity))
      (ih (Peeling.remainder D f) (Peeling.remainder_nonneg D f hf)
        (fun C hC => hshape C (List.mem_cons_of_mem D hC)))

theorem pair_replacement_potential_budget
    {B : Finset G} (hB : B.Nonempty) {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (shape : Finset G → Finset G)
    (hshape : ∀ D, Admissible D → (shape D).Nonempty)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
      (replacementPotentialSum B B shape g f cs + replacementPotentialSum B B shape f' g ds) ≤
        ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) -
          ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) := by
  have hfirst := replacementPotentialSum_le_cost B B hB shape g hg hgsupport f hf cs
    (fun D hD => hshape D (hF.admissible_mem D hD))
  have hsecond := replacementPotentialSum_le_cost B B hB shape f'
    (fun x => (hF.bounds hf x).1) (hF.supported hf hfsupport) g hg ds
    (fun D hD => hshape D (hG.admissible_mem D hD))
  exact (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
    (by positivity)).trans (Peeling.pair_potential_budget hF hG hK hkappa hf hg hfsupport hgsupport)

theorem pair_replacement_contraction
    {B : Finset G} (hB : B.Nonempty) {Admissible : Finset G → Prop} {K kappa rho : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hrho : 1 / 2 ≤ rho) (shape : Finset G → Finset G)
    (hshape : ∀ D, Admissible D → (shape D).Nonempty)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    replacementPotentialSum B B shape g f cs + replacementPotentialSum B B shape f' g ds +
      rho * ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) ≤
        rho * ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) := by
  have hbudget := pair_replacement_potential_budget hB hF hG hK hkappa shape hshape hf hg
    hfsupport hgsupport
  apply Peeling.contraction_after_peeling
    (add_nonneg (replacementPotentialSum_nonneg B B shape g hg f hf cs)
      (replacementPotentialSum_nonneg B B shape f' (fun x => (hF.bounds hf x).1) g hg ds))
    hKfactor hrho
  linarith

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MatchedFlatDecay
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def flatComparisonDelta (epsilon : ℝ) : ℝ := epsilon / (4 * (2 + epsilon))

theorem flatComparisonDelta_spec {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < flatComparisonDelta epsilon ∧ flatComparisonDelta epsilon ≤ 1 / 4 ∧
      1 + 2 * flatComparisonDelta epsilon ≤
        (1 + epsilon) * (1 - 2 * flatComparisonDelta epsilon) := by
  have hden : 0 < 4 * (2 + epsilon) := by positivity
  have hprod : flatComparisonDelta epsilon * (4 * (2 + epsilon)) = epsilon :=
    div_mul_cancel₀ _ hden.ne'
  refine ⟨div_pos hepsilon hden, ?_, ?_⟩
  · unfold flatComparisonDelta
    apply (div_le_iff₀ hden).mpr
    linarith
  · nlinarith

theorem exp_mul_half_pow_le {a b : ℝ} (q : ℕ)
    (hq : a + b ≤ (q : ℝ) * Real.log 2) :
    Real.exp a * (1 / 2 : ℝ) ^ q ≤ Real.exp (-b) := by
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hhalf, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem flat_exception_error_le {A B D p W M : ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hWcap : W ≤ Real.exp (A * p)) (hMcap : M ≤ Real.exp (B * p))
    (q : ℕ) (hq : (A + B + D + Real.log 3) * p ≤ (q : ℝ) * Real.log 2) :
    W * (M + 2) * (1 / 2 : ℝ) ^ q ≤ Real.exp (-(D * p)) := by
  have hp0 : 0 ≤ p := by linarith
  have hone : 1 ≤ Real.exp (B * p) := Real.one_le_exp_iff.mpr (mul_nonneg hB hp0)
  have hMtwo : M + 2 ≤ 3 * Real.exp (B * p) := by linarith
  have hproduct : W * (M + 2) ≤ 3 * Real.exp ((A + B) * p) := by
    calc
      _ ≤ Real.exp (A * p) * (3 * Real.exp (B * p)) :=
        mul_le_mul hWcap hMtwo (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  have hthreshold : Real.log 3 + (A + B) * p + D * p ≤ (q : ℝ) * Real.log 2 := by
    have hlog := mul_le_mul_of_nonneg_left hp hlog3
    nlinarith
  calc
    _ ≤ (3 * Real.exp ((A + B) * p)) * (1 / 2 : ℝ) ^ q :=
      mul_le_mul_of_nonneg_right hproduct (by positivity)
    _ = Real.exp (Real.log 3 + (A + B) * p) * (1 / 2 : ℝ) ^ q := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    _ ≤ _ := exp_mul_half_pow_le q hthreshold

theorem exists_flat_moment_slope {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℝ, 1 ≤ p → ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ C * p ∧
      (A + B + D + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2 := by
  let R : ℝ := (A + B + D + Real.log 3) / (2 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hR : 0 ≤ R := div_nonneg (by positivity) (by positivity)
  have hRprod : R * (2 * Real.log 2) = A + B + D + Real.log 3 :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨R + 2, by linarith, ?_⟩
  intro p hp
  let m : ℕ := ⌈(R + 1) * p⌉₊
  have hp0 : 0 ≤ p := by linarith
  have hlow : (R + 1) * p ≤ (m : ℝ) := Nat.le_ceil _
  have hhigh : (m : ℝ) < (R + 1) * p + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmreal : 0 < (m : ℝ) := by nlinarith [mul_nonneg hR hp0]
  have hm : 0 < m := by exact_mod_cast hmreal
  refine ⟨m, hm, by nlinarith, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 2 * Real.log 2 by positivity)
  have heq : (R + 1) * p * (2 * Real.log 2) =
      (A + B + D + Real.log 3) * p + p * (2 * Real.log 2) := by
    calc
      _ = R * (2 * Real.log 2) * p + p * (2 * Real.log 2) := by ring
      _ = _ := by rw [hRprod]
  rw [heq] at hmul
  push_cast
  nlinarith [mul_nonneg hp0 hlog2.le]

end Erdos3

end

section

namespace Erdos3

theorem exp_extra_decay_le_half {D p : ℝ} (hp : 1 ≤ p) :
    Real.exp (-((D + 1) * p)) ≤ Real.exp (-(D * p)) / 2 := by
  have htwo : (2 : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  calc
    _ = Real.exp (-(D * p)) / Real.exp p := by
      rw [← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) htwo

theorem flat_total_error_le_exp {A B D p W M delta eta : ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hWcap : W ≤ Real.exp (A * p)) (hMcap : M ≤ Real.exp (B * p))
    (hdelta : 0 ≤ delta) (hdelta2 : delta ≤ 1 / 2)
    (heta : eta ≤ Real.exp (-(D * p)) / 4)
    (q : ℕ) (hq : (A + B + (D + 1) + Real.log 3) * p ≤ (q : ℝ) * Real.log 2) :
    (1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q ≤ Real.exp (-(D * p)) := by
  have hexception := (flat_exception_error_le hp hB hM hWcap hMcap q hq).trans
    (exp_extra_decay_le_half (D := D) hp)
  have hmean := mul_le_mul_of_nonneg_left heta (show 0 ≤ 1 + 2 * delta by positivity)
  have hsmall := mul_le_mul_of_nonneg_right hdelta2 (Real.exp_nonneg (-(D * p)))
  nlinarith

end Erdos3

end

section

namespace Erdos3.LocalConvolution

theorem unbalanced_error_control {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    0 < c / 64 ∧ c / 64 ≤ 1 ∧
      1 + c / 8 ≤ (1 + c / 4) * (1 - c / 64 - c / 64) ∧
      1 + c / 16 ≤ (1 + c / 4) * (1 - c / 64 - c / 64) - c / 64 - c / 64 := by
  have hquad : 0 ≤ c * (1 - c) := mul_nonneg hc.le (sub_nonneg.mpr hc1)
  constructor
  · positivity
  constructor
  · linarith
  constructor <;> nlinarith

theorem exists_unbalanced_moment_threshold {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ m' ≥ m,
      (1 + c / 4) ^ (2 * m') ≤ (c / 64) / 2 * (1 + c / 2) ^ (2 * m') := by
  obtain ⟨q₀, hq₀⟩ := exists_moment_separation
    (show 0 < 1 + c / 2 by linarith) (show 0 ≤ 1 + c / 4 by linarith)
    (show 1 + c / 4 < 1 + c / 2 by linarith) (show 0 < c / 64 by positivity)
  refine ⟨q₀ + 1, by omega, ?_⟩
  intro m hm m' hm'
  exact hq₀ (2 * m') (by omega)

end Erdos3.LocalConvolution

end

section

namespace Erdos3

theorem exists_joint_moment_orders {A B D c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hc : 0 < c) (R : ℕ) (hR : 0 < R) :
    ∃ C H : ℝ, 1 ≤ C ∧ 0 ≤ H ∧ ∀ p : ℝ, 1 ≤ p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ C * p ∧
        (A + B + D + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2 ∧
        ∀ m' : ℕ, m ≤ m' → m' ≤ R * m →
          ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
          (1 + c / 4) ^ (2 * m') ≤ (c / 64) / 2 * (1 + c / 2) ^ (2 * m') := by
  obtain ⟨C₀, hC₀, hflat⟩ := exists_flat_moment_slope hA hB hD
  obtain ⟨m₀, _, hsep⟩ := LocalConvolution.exists_unbalanced_moment_threshold hc
  let C := C₀ + (m₀ : ℝ)
  let H := 2 * (R : ℝ) * C
  have hC : 1 ≤ C := by
    dsimp [C]
    have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨C, H, hC, hH, ?_⟩
  intro p hp
  obtain ⟨m₁, hm₁, hm₁C, horder⟩ := hflat p hp
  let m := m₁ + m₀
  have hm : 0 < m := by dsimp [m]; omega
  have hmC : (m : ℝ) ≤ C * p := by
    have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)
    dsimp [m, C]
    push_cast
    nlinarith
  refine ⟨m, hm, hmC, ?_, ?_⟩
  · apply horder.trans
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    exact_mod_cast (show 2 * m₁ ≤ 2 * m by dsimp [m]; omega)
  · intro m' hmm' hm'R
    refine ⟨?_, hsep m (by dsimp [m]; omega) m' hmm'⟩
    have hm'Rreal : (m' : ℝ) ≤ (R : ℝ) * m := by exact_mod_cast hm'R
    have hmul := mul_le_mul_of_nonneg_left hmC (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    dsimp [H]
    push_cast
    nlinarith

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem matched_flat_integral_decay
    (L S : Finset G) (A B f g : G → ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) {q : ℕ} (hq : 0 < q)
    {epsilon delta W M eta a b D p : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hp : 1 ≤ p) (hb : 0 ≤ b) (hWcap : W ≤ Real.exp (a * p)) (hMcap : M ≤ Real.exp (b * p))
    (heta : eta ≤ Real.exp (-(D * p)) / 4)
    (horder : (a + b + (D + 1) + Real.log 3) * p ≤ (q : ℝ) * Real.log 2)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ W) (hB : ∀ x, 0 ≤ B x ∧ B x ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hgcap : ∀ x, g x / v ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmean : (𝔼 x ∈ L, f x) = u)
    (hflat : LocalConvolution.sumLp S
      (fun x => LocalConvolution.convolution L (fun y => f y / u) (fun y => g y / v) x - 1) q ≤ delta)
    (hmean : (𝔼 s ∈ S, 𝔼 t ∈ S, (A (s + t) - B (s + t))) ≤ eta) :
    matchedIntegral L S (fun x => A x - (1 + epsilon) * B x) f g ≤
      Real.exp (-(D * p)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hbase := matched_flat_integral_le_normalized L S A B f g hu hv hq hW hM hepsilon
    hdelta hdelta2 hcoeff hA hB hf hg hgcap hfsupport hfmean hflat hmean
  have herr := flat_total_error_le_exp hp hb hM hWcap hMcap hdelta.le hdelta2 heta q horder
  have hroot : u * v ≤ (u * v) ^ (1 / 4 : ℝ) :=
    Real.self_le_rpow_of_le_one (mul_nonneg hu.le hv.le)
      ((mul_le_mul hu1 hv1 hv.le (by norm_num)).trans_eq (one_mul 1)) (by norm_num)
  calc
    _ ≤ (u * v) * Real.exp (-(D * p)) :=
      hbase.trans (mul_le_mul_of_nonneg_left herr (mul_nonneg hu.le hv.le))
    _ ≤ (u * v) ^ (1 / 4 : ℝ) * Real.exp (-(D * p)) :=
      mul_le_mul_of_nonneg_right hroot (Real.exp_nonneg _)
    _ = _ := mul_comm _ _

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PeelingCellCaps
noncomputable section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem exists_terminal_pair (B : Finset G) (Admissible : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f g : G → ℝ) :
    ∃ f' g' cs ds, Chain B Admissible K kappa f f' cs ∧ Chain B Admissible K kappa g g' ds ∧
      ((𝔼 x ∈ B, f' x) < kappa ∨ (𝔼 x ∈ B, g' x) < kappa ∨
        ((∀ C, Admissible C → (𝔼 x ∈ C, f' x) ≤ K * (𝔼 x ∈ B, f' x)) ∧
         (∀ C, Admissible C → (𝔼 x ∈ C, g' x) ≤ K * (𝔼 x ∈ B, g' x)))) := by
  classical
  by_cases hgsmall : (𝔼 x ∈ B, g x) < kappa
  · exact ⟨f, g, [], [], Chain.nil f, Chain.nil g, Or.inr (Or.inl hgsmall)⟩
  obtain ⟨f', cs, hF, hfstop⟩ := exists_terminal_chain B Admissible hK hkappa f
  by_cases hfsmall : (𝔼 x ∈ B, f' x) < kappa
  · exact ⟨f', g, cs, [], hF, Chain.nil g, Or.inl hfsmall⟩
  have hffree := hfstop.resolve_left hfsmall
  obtain ⟨g', ds, hG, hgstop⟩ := exists_terminal_chain B Admissible hK hkappa g
  refine ⟨f', g', cs, ds, hF, hG, Or.inr ?_⟩
  rcases hgstop with hgsmall | hgfree
  · exact Or.inl hgsmall
  · exact Or.inr ⟨hffree, hgfree⟩

theorem exists_budgeted_terminal_pair (B : Finset G) (Admissible : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    ∃ f' g' cs ds, Chain B Admissible K kappa f f' cs ∧ Chain B Admissible K kappa g g' ds ∧
      cs.length + ds.length ≤ (positiveSupport f).card + (positiveSupport g).card ∧
      (∀ x, 0 ≤ f' x ∧ f' x ≤ f x) ∧ (∀ x, 0 ≤ g' x ∧ g' x ≤ g x) ∧
      (∀ x, x ∉ B → f' x = 0) ∧ (∀ x, x ∉ B → g' x = 0) ∧
      (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
          (potentialCost B (𝔼 x ∈ B, g x) f cs + potentialCost B (𝔼 x ∈ B, f' x) g ds) ≤
        ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) -
          ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) ∧
      (K * kappa) * (coefficientCost B cs + coefficientCost B ds) ≤
        ((𝔼 x ∈ B, f x) - 𝔼 x ∈ B, f' x) + ((𝔼 x ∈ B, g x) - 𝔼 x ∈ B, g' x) ∧
      ((𝔼 x ∈ B, f' x) < kappa ∨ (𝔼 x ∈ B, g' x) < kappa ∨
        ((∀ C, Admissible C → (𝔼 x ∈ C, f' x) ≤ K * (𝔼 x ∈ B, f' x)) ∧
         (∀ C, Admissible C → (𝔼 x ∈ C, g' x) ≤ K * (𝔼 x ∈ B, g' x)))) := by
  obtain ⟨f', g', cs, ds, hF, hG, hterminal⟩ := exists_terminal_pair B Admissible hK hkappa f g
  exact ⟨f', g', cs, ds, hF, hG,
    Nat.add_le_add (hF.length_le_support hK hkappa) (hG.length_le_support hK hkappa),
    hF.bounds hf, hG.bounds hg, hF.supported hf hfsupport, hG.supported hg hgsupport,
    pair_potential_budget hF hG hK hkappa hf hg hfsupport hgsupport,
    pair_coefficient_budget hF hG hK.le hfsupport hgsupport, hterminal⟩

end Erdos3.Peeling

end

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def translatedCellFamily (Shape : Finset G → Prop) (A : Finset G) : Prop :=
  ∃ C, Shape C ∧ ∃ z : G, A = C.image (fun t => z + t)

omit [Fintype G] in
theorem cap_of_translated_terminal (B : Finset G) (Shape : Finset G → Prop)
    (f : G → ℝ) {K : ℝ}
    (hflat : ∀ A, translatedCellFamily Shape A → (𝔼 x ∈ A, f x) ≤ K * (𝔼 x ∈ B, f x)) :
    ∀ C, Shape C → ∀ z, cellAverage C f z ≤ K * (𝔼 x ∈ B, f x) := by
  intro C hC z
  have h := hflat (C.image (fun t => z + t)) ⟨C, hC, z, rfl⟩
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)] at h
  exact h

theorem exists_terminal_pair_with_cell_caps (B : Finset G) (Shape : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f g : G → ℝ) :
    ∃ f' g' cs ds,
      Chain B (translatedCellFamily Shape) K kappa f f' cs ∧
      Chain B (translatedCellFamily Shape) K kappa g g' ds ∧
      ((𝔼 x ∈ B, f' x) < kappa ∨ (𝔼 x ∈ B, g' x) < kappa ∨
        ((∀ C, Shape C → ∀ z, cellAverage C f' z ≤ K * (𝔼 x ∈ B, f' x)) ∧
         (∀ C, Shape C → ∀ z, cellAverage C g' z ≤ K * (𝔼 x ∈ B, g' x)))) := by
  obtain ⟨f', g', cs, ds, hF, hG, hterminal⟩ :=
    exists_terminal_pair B (translatedCellFamily Shape) hK hkappa f g
  refine ⟨f', g', cs, ds, hF, hG, ?_⟩
  rcases hterminal with hfsmall | hgsmall | ⟨hfflat, hgflat⟩
  · exact Or.inl hfsmall
  · exact Or.inr (Or.inl hgsmall)
  · exact Or.inr (Or.inr ⟨cap_of_translated_terminal B Shape f' hfflat,
      cap_of_translated_terminal B Shape g' hgflat⟩)

end Erdos3.Peeling

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PeelingChildBound
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def replacementIntegralSum (A Q : Finset G) (shape : Finset G → Finset G)
    (a g : G → ℝ) : (G → ℝ) → List (Finset G) → ℝ
  | _, [] => 0
  | f, D :: ds => (D.card : ℝ) / A.card * replacementIntegral D Q (shape D) a f g +
      replacementIntegralSum A Q shape a g (Peeling.remainder D f) ds

variable [Fintype G]

theorem chain_replacement_integral_error
    {A : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' : G → ℝ} {ds : List (Finset G)} (h : Peeling.Chain A Admissible K kappa f f' ds)
    (Q : Finset G) (shape : Finset G → Finset G) (a g : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta) (ha : ∀ x, |a x| ≤ M)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, x ∉ A → f x = 0) →
    |bilinearIntegral A Q a f g -
      (bilinearIntegral A Q a f' g + replacementIntegralSum A Q shape a g f ds)| ≤
        (M * eta) * Peeling.coefficientCost A ds := by
  induction h with
  | nil f => intro _ _; simp [replacementIntegralSum, Peeling.coefficientCost]
  | @step f f' ds D _ hD _ _ ih =>
    intro hf hsupport
    have hrem : ∀ x, 0 ≤ Peeling.remainder D f x ∧ Peeling.remainder D f x ≤ 1 := by
      intro x
      exact ⟨Peeling.remainder_nonneg D f (fun y => (hf y).1) x,
        (Peeling.remainder_le D f (fun y => (hf y).1) x).trans (hf x).2⟩
    have htail := ih hrem (Peeling.remainder_supported A D f hsupport)
    obtain ⟨hDn, hCn, hTV⟩ := hshape D hD
    have hstep := abs_slice_sub_replacement_le A Q D (shape D) hDn hCn a f g
      hM heta ha hf hg hsupport hTV
    rw [bilinearIntegral_peeling A Q D a f g]
    simp only [replacementIntegralSum, Peeling.coefficientCost, List.map_cons,
      List.sum_cons] at htail ⊢
    calc
      _ = |(bilinearIntegral A Q a (Peeling.remainder D f) g -
          (bilinearIntegral A Q a f' g +
            replacementIntegralSum A Q shape a g (Peeling.remainder D f) ds)) +
          (bilinearIntegral A Q a (Peeling.slice D f) g -
            (D.card : ℝ) / A.card * replacementIntegral D Q (shape D) a f g)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add htail hstep
      _ = _ := by ring

theorem pair_replacement_integral_error
    {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (shape : Finset G → Finset G) (a : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass B (y - t) - realUniformMass B y|) ≤ eta) :
    |bilinearIntegral B B a f g -
      (bilinearIntegral B B a f' g' + replacementIntegralSum B B shape a g f cs +
        replacementIntegralSum B B shape a f' g ds)| ≤
      (M * eta) * (Peeling.coefficientCost B cs + Peeling.coefficientCost B ds) := by
  have hf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ 1 := by
    intro x
    have h := hF.bounds (fun y => (hf y).1) x
    exact ⟨h.1, h.2.trans (hf x).2⟩
  have hfirst := chain_replacement_integral_error hF B shape a g hM heta ha hg hshape hf hfsupport
  have hsecond := chain_replacement_integral_error hG B shape a f' hM heta ha hf' hshape hg hgsupport
  rw [bilinearIntegral_swap B B a g f', bilinearIntegral_swap B B a g' f'] at hsecond
  calc
    _ = |(bilinearIntegral B B a f g -
        (bilinearIntegral B B a f' g + replacementIntegralSum B B shape a g f cs)) +
        (bilinearIntegral B B a f' g -
          (bilinearIntegral B B a f' g' + replacementIntegralSum B B shape a f' g ds))| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hfirst hsecond
    _ = _ := by ring

theorem pair_replacement_integral_error_le_mass
    {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (shape : Finset G → Finset G) (a : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass B (y - t) - realUniformMass B y|) ≤ eta) :
    |bilinearIntegral B B a f g -
      (bilinearIntegral B B a f' g' + replacementIntegralSum B B shape a g f cs +
        replacementIntegralSum B B shape a f' g ds)| ≤
      (M * eta) * (((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa)) :=
  (pair_replacement_integral_error hF hG shape a hM heta ha hf hg hfsupport hgsupport hshape).trans
    (Peeling.weighted_pair_error_le hF hG hK hkappa (mul_nonneg hM heta)
      (fun x => (hf x).1) (fun x => (hg x).1) hfsupport hgsupport)

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem replacementIntegral_le_of_cellBilinearBound
    (D Q C : Finset G) (a f g : G → ℝ) (origin : G) {T : ℝ}
    (hD : ∃ x, D = C.image (fun r => x + r)) (hbound : CellBilinearBound C a T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    replacementIntegral D Q C (fun r => a (origin + r)) f g ≤ T * replacementPotential D Q C f g := by
  obtain ⟨x, rfl⟩ := hD
  rw [replacementIntegral_eq_cells]
  unfold replacementPotential
  rw [expect_translated_cell]
  calc
    _ ≤ 𝔼 y ∈ Q, T * (cellAverage C f x * cellAverage C g y) ^ (1 / 4 : ℝ) := by
      apply Finset.expect_le_expect
      intro y _
      exact translated_integral_le_of_cellBilinearBound C a f g origin x y hbound hf hg
    _ = _ := (Finset.mul_expect _ _ T).symm

theorem replacementIntegralSum_le_of_cellBilinearBound
    (A Q : Finset G) (shape : Finset G → Finset G) (a g : G → ℝ) (origin : G)
    (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) {T : ℝ} (ds : List (Finset G))
    (hshape : ∀ D ∈ ds, (∃ x, D = (shape D).image (fun r => x + r)) ∧
      CellBilinearBound (shape D) a T)
    (f : G → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    replacementIntegralSum A Q shape (fun r => a (origin + r)) g f ds ≤
      T * replacementPotentialSum A Q shape g f ds := by
  induction ds generalizing f with
  | nil => simp [replacementIntegralSum, replacementPotentialSum]
  | cons D ds ih =>
    have hrem : ∀ r, 0 ≤ Peeling.remainder D f r ∧ Peeling.remainder D f r ≤ 1 := by
      intro r
      exact ⟨Peeling.remainder_nonneg D f (fun t => (hf t).1) r,
        (Peeling.remainder_le D f (fun t => (hf t).1) r).trans (hf r).2⟩
    have hhead := replacementIntegral_le_of_cellBilinearBound D Q (shape D) a f g origin
      (hshape D List.mem_cons_self).1 (hshape D List.mem_cons_self).2 hf hg
    have htail := ih (fun C hC => hshape C (List.mem_cons_of_mem D hC)) (Peeling.remainder D f) hrem
    simp only [replacementIntegralSum, replacementPotentialSum]
    calc
      _ ≤ (D.card : ℝ) / A.card * (T * replacementPotential D Q (shape D) f g) +
          T * replacementPotentialSum A Q shape g (Peeling.remainder D f) ds :=
        add_le_add (mul_le_mul_of_nonneg_left hhead (by positivity)) htail
      _ = _ := by ring

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem peeling_parent_bound_of_remainder
    {B : Finset G} (hB : B.Nonempty) {Admissible : Finset G → Prop}
    {K kappa T rho error M eta : ℝ} {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hT : 0 ≤ T) (hrho : 1 / 2 ≤ rho) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (shape : Finset G → Finset G) (a : G → ℝ) (origin : G)
    (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      (∃ x, D = (shape D).image (fun r => x + r)) ∧ CellBilinearBound (shape D) a T ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass B (y - t) - realUniformMass B y|) ≤ eta)
    (hremainder : bilinearIntegral B B (fun r => a (origin + r)) f' g' ≤
      T * rho * ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) + error) :
    bilinearIntegral B B (fun r => a (origin + r)) f g ≤
      T * rho * ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) + error +
        (M * eta) * (((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa)) := by
  have hf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ 1 := by
    intro x
    have h := hF.bounds (fun y => (hf y).1) x
    exact ⟨h.1, h.2.trans (hf x).2⟩
  have hfirst := replacementIntegralSum_le_of_cellBilinearBound B B shape a g origin hg cs
    (fun D hD => ⟨(hshape D (hF.admissible_mem D hD)).2.2.1,
      (hshape D (hF.admissible_mem D hD)).2.2.2.1⟩) f hf
  have hsecond := replacementIntegralSum_le_of_cellBilinearBound B B shape a f' origin hf' ds
    (fun D hD => ⟨(hshape D (hG.admissible_mem D hD)).2.2.1,
      (hshape D (hG.admissible_mem D hD)).2.2.2.1⟩) g hg
  have hbudget := pair_replacement_contraction hB hF hG hK hkappa hKfactor hrho shape
    (fun D hD => (hshape D hD).2.1) (fun x => (hf x).1) (fun x => (hg x).1)
    hfsupport hgsupport
  have hbudgetT := mul_le_mul_of_nonneg_left hbudget hT
  have herr := pair_replacement_integral_error_le_mass hF hG hK hkappa shape
    (fun r => a (origin + r)) hM heta (fun r => ha (origin + r)) hf hg hfsupport hgsupport
    (fun D hD => ⟨(hshape D hD).1, (hshape D hD).2.1, (hshape D hD).2.2.2.2⟩)
  have herrUpper := (abs_le.mp herr).2
  nlinarith only [hfirst, hsecond, hbudgetT, hremainder, herrUpper]

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RefinementErrorNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

theorem tiny_product_quarter_le {u v kappa : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    (hsmall : u ≤ kappa ∨ v ≤ kappa) :
    u * v ≤ kappa ^ (3 / 4 : ℝ) * (u * v) ^ (1 / 4 : ℝ) := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have huvK : u * v ≤ kappa := by
    rcases hsmall with hsmall | hsmall
    · calc
        u * v ≤ u := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv1 hu
        _ ≤ kappa := hsmall
    · calc
        u * v ≤ v := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu1 hv
        _ ≤ kappa := hsmall
  by_cases hzero : u * v = 0
  · simp only [hzero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, le_refl]
  have hpos : 0 < u * v := lt_of_le_of_ne huv (Ne.symm hzero)
  calc
    _ = (u * v) ^ (3 / 4 : ℝ) * (u * v) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow huv huvK (by norm_num)) (Real.rpow_nonneg huv _)

variable {G : Type*} [AddCommGroup G]

theorem tiny_cell_integral_le (B : Finset G) (hB : B.Nonempty) (a f g : G → ℝ) (origin : G)
    {M kappa : ℝ} (hM : 0 ≤ M) (ha : ∀ r, a r ≤ M)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (htiny : min (𝔼 r ∈ B, f r) (𝔼 r ∈ B, g r) < kappa) :
    bilinearIntegral B B (fun r => a (origin + r)) f g ≤
      (M * kappa ^ (3 / 4 : ℝ)) * ((𝔼 r ∈ B, f r) * (𝔼 r ∈ B, g r)) ^ (1 / 4 : ℝ) := by
  have hu : 0 ≤ 𝔼 r ∈ B, f r := Finset.expect_nonneg (fun r _ => (hf r).1)
  have hv : 0 ≤ 𝔼 r ∈ B, g r := Finset.expect_nonneg (fun r _ => (hg r).1)
  have hu1 : (𝔼 r ∈ B, f r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ B) => (hf r).2)).trans_eq (Finset.expect_const hB 1)
  have hv1 : (𝔼 r ∈ B, g r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ B) => (hg r).2)).trans_eq (Finset.expect_const hB 1)
  have hprod := tiny_product_quarter_le hu hv hu1 hv1 ((min_lt_iff.mp htiny).imp le_of_lt le_of_lt)
  have h := bilinearIntegral_le B B (fun r => a (origin + r)) f g
    (fun r => ha (origin + r)) (fun r => (hf r).1) (fun r => (hg r).1)
  have hscaled := mul_le_mul_of_nonneg_left hprod hM
  nlinarith only [h, hscaled]

omit [AddCommGroup G] in
theorem quarter_cell_potential_mono (B : Finset G) (f f' g g' : G → ℝ)
    (hf' : ∀ r, 0 ≤ f' r) (hg' : ∀ r, 0 ≤ g' r)
    (hff' : ∀ r, f' r ≤ f r) (hgg' : ∀ r, g' r ≤ g r) :
    ((𝔼 r ∈ B, f' r) * (𝔼 r ∈ B, g' r)) ^ (1 / 4 : ℝ) ≤
      ((𝔼 r ∈ B, f r) * (𝔼 r ∈ B, g r)) ^ (1 / 4 : ℝ) := by
  have hF := Finset.expect_nonneg (s := B) (fun r _ => hf' r)
  have hG := Finset.expect_nonneg (s := B) (fun r _ => hg' r)
  have hFl := Finset.expect_le_expect (s := B) (fun r _ => hff' r)
  have hGl := Finset.expect_le_expect (s := B) (fun r _ => hgg' r)
  exact Real.rpow_le_rpow (mul_nonneg hF hG) (mul_le_mul hFl hGl hG (hF.trans hFl)) (by norm_num)

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

theorem cutoff_sq_le_quarter_potential {u v cutoff : ℝ}
    (hcutoff : 0 ≤ cutoff) (hu : cutoff ≤ u) (hv : cutoff ≤ v)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    cutoff ^ 2 ≤ (u * v) ^ (1 / 4 : ℝ) := by
  have hu0 : 0 ≤ u := hcutoff.trans hu
  have hv0 : 0 ≤ v := hcutoff.trans hv
  have hprod : u * v ≤ 1 := by nlinarith
  calc
    cutoff ^ 2 ≤ u * v := by
      simpa only [pow_two] using mul_le_mul hu hv hcutoff hu0
    _ ≤ _ := Real.self_le_rpow_of_le_one (mul_nonneg hu0 hv0) hprod (by norm_num)

theorem refinement_error_le_potential {u v cutoff K error loss : ℝ}
    (hcutoff : 0 < cutoff) (hK : 0 < K) (herror : 0 ≤ error) (hloss : 0 ≤ loss)
    (hu : cutoff ≤ u) (hv : cutoff ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    error + loss * ((u + v) / (K * cutoff)) ≤
      (error / cutoff ^ 2 + 2 * loss / (K * cutoff ^ 3)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hpotential := cutoff_sq_le_quarter_potential hcutoff.le hu hv hu1 hv1
  have he : error ≤ error / cutoff ^ 2 * (u * v) ^ (1 / 4 : ℝ) := by
    calc
      error = error / cutoff ^ 2 * cutoff ^ 2 := by
        exact (div_mul_cancel₀ error (pow_ne_zero 2 hcutoff.ne')).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpotential (div_nonneg herror (sq_nonneg cutoff))
  have hl : loss * ((u + v) / (K * cutoff)) ≤
      (2 * loss / (K * cutoff ^ 3)) * (u * v) ^ (1 / 4 : ℝ) := by
    calc
      loss * ((u + v) / (K * cutoff)) ≤ loss * (2 / (K * cutoff)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith)
          (mul_pos hK hcutoff).le) hloss
      _ = (2 * loss / (K * cutoff ^ 3)) * cutoff ^ 2 := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpotential (by positivity)
  nlinarith only [he, hl]

variable {G : Type*} [AddCommGroup G]

theorem cellBilinearBound_of_refinement
    (C : Finset G) (hC : C.Nonempty) (a : G → ℝ)
    {W cutoff K T epsilon error loss : ℝ}
    (hW : 0 ≤ W) (ha : ∀ r, a r ≤ W) (hcutoff : 0 < cutoff) (hK : 0 < K)
    (hT : 0 ≤ T) (herror : 0 ≤ error) (hloss : 0 ≤ loss)
    (htiny : W * cutoff ^ (3 / 4 : ℝ) ≤ epsilon)
    (hstep : ∀ origin : G, ∀ f g : G → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      (∀ r, r ∉ C → f r = 0) → (∀ r, r ∉ C → g r = 0) →
      cutoff ≤ (𝔼 r ∈ C, f r) → cutoff ≤ (𝔼 r ∈ C, g r) →
      bilinearIntegral C C (fun r => a (origin + r)) f g ≤
        (T + epsilon) * ((𝔼 r ∈ C, f r) * (𝔼 r ∈ C, g r)) ^ (1 / 4 : ℝ) + error +
          loss * (((𝔼 r ∈ C, f r) + 𝔼 r ∈ C, g r) / (K * cutoff))) :
    CellBilinearBound C a
      (T + epsilon + error / cutoff ^ 2 + 2 * loss / (K * cutoff ^ 3)) := by
  intro origin f g hf hg hfs hgs
  have hu1 : (𝔼 r ∈ C, f r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ C) => (hf r).2)).trans_eq (Finset.expect_const hC 1)
  have hv1 : (𝔼 r ∈ C, g r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ C) => (hg r).2)).trans_eq (Finset.expect_const hC 1)
  have hPhi : 0 ≤ ((𝔼 r ∈ C, f r) * (𝔼 r ∈ C, g r)) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (Finset.expect_nonneg (fun r _ => (hf r).1))
      (Finset.expect_nonneg (fun r _ => (hg r).1))) _
  by_cases hsmall : min (𝔼 r ∈ C, f r) (𝔼 r ∈ C, g r) < cutoff
  · have h := tiny_cell_integral_le C hC a f g origin hW ha hf hg hsmall
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hPhi
    have he : 0 ≤ error / cutoff ^ 2 := by positivity
    have hl : 0 ≤ 2 * loss / (K * cutoff ^ 3) := by positivity
    linarith
  · obtain ⟨hu, hv⟩ := le_min_iff.mp (le_of_not_gt hsmall)
    have h := hstep origin f g hf hg hfs hgs hu hv
    have he := refinement_error_le_potential hcutoff hK herror hloss hu hv hu1 hv1
    nlinarith only [h, he]

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MatchedPotentialContraction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem matched_potential_contraction
    (L S C : Finset G) (hL : L.Nonempty) (hLsymm : -L = L)
    (hS : S.Nonempty) (hC : C.Nonempty) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hgsupport : ∀ x, x ∉ L → g x = 0)
    {u v M K c eta : ℝ} (hu : 0 < u) (hv : 0 < v) (heta : 0 ≤ eta)
    (hmeanf : (𝔼 x ∈ L, f x) ≤ u) (hmeang : (𝔼 x ∈ L, g x) ≤ v)
    (hcapg : ∀ x, g x / v ≤ M)
    (hcellf : ∀ x, cellAverage C f x / u ≤ K)
    (hcellg : ∀ x, cellAverage C g x / v ≤ K)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ eta)
    (hsecond :
      (1 + c + M ^ 2 * eta ≤ 𝔼 x ∈ L, cellAverage C (fun y => f y / u) x ^ 2) ∨
      (1 + c + M ^ 2 * eta ≤ 𝔼 x ∈ L, cellAverage C (fun y => g y / v) x ^ 2)) :
    (𝔼 z ∈ matchedCellSpace L S,
      (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
      (1 - c / (4 * (1 + Real.sqrt K) ^ 2)) * (u * v) ^ (1 / 4 : ℝ) := by
  apply normalized_quarter_potential_contraction_either (matchedCellSpace L S)
    (matchedCellSpace_nonempty hL hS) (matchedFirstCell C f) (matchedSecondCell C g) hu hv
    (fun z => cellAverage_nonneg C f hf z.1)
    (fun z => cellAverage_nonneg C g hg (-z.1 + z.2.1 + z.2.2))
    ((mean_matchedFirstCell_le L S C hS hC f hf hfsupport).trans hmeanf)
    ((mean_matchedSecondCell_le L S C hS hC g hg hgsupport).trans hmeang)
    (fun z => hcellf z.1) (fun z => hcellg (-z.1 + z.2.1 + z.2.2))
  rcases hsecond with hsecond | hsecond
  · left
    have heq :
        (𝔼 z ∈ matchedCellSpace L S, (matchedFirstCell C f z / u) ^ 2) =
          𝔼 x ∈ L, cellAverage C (fun y => f y / u) x ^ 2 := by
      simp only [matchedCellSpace, Finset.expect_product, matchedFirstCell,
        cellAverage_div, Finset.expect_const hS]
    rw [heq]
    linarith [mul_nonneg (sq_nonneg M) heta]
  · right
    have hnormg : ∀ x, 0 ≤ g x / v ∧ g x / v ≤ M :=
      fun x => ⟨div_nonneg (hg x) hv.le, hcapg x⟩
    have hshift := matchedSecondCell_second_moment_ge L S C hLsymm hS hC
      (fun y => g y / v) hnormg hTV
    have heq :
        (𝔼 z ∈ matchedCellSpace L S, matchedSecondCell C (fun y => g y / v) z ^ 2) =
          𝔼 z ∈ matchedCellSpace L S, (matchedSecondCell C g z / v) ^ 2 := by
      simp only [matchedSecondCell, cellAverage_div]
    rw [heq] at hshift
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SmallRatioPotential
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem small_ratio_quarter_potential_le_either {a b u v c₀ K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hau : a ≤ K * u) (hbv : b ≤ K * v)
    (hsmall : a ≤ c₀ * u ∨ b ≤ c₀ * v)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    (a * b) ^ (1 / 4 : ℝ) ≤ (u * v) ^ (1 / 4 : ℝ) / 2 := by
  rcases hsmall with hsmall | hsmall
  · exact small_ratio_quarter_potential_le ha hb hu hv hc₀ hK hsmall hbv hfactor
  · simpa only [mul_comm] using
      small_ratio_quarter_potential_le hb ha hv hu hc₀ hK hsmall hau hfactor

variable {G : Type*} [AddCommGroup G]

noncomputable def smallRatioCenterPotential (L : Finset G) (f g : G → ℝ)
    (u v c₀ : ℝ) (x y : G) : ℝ := by
  classical
  exact if cellAverage L f x < c₀ * u ∨ cellAverage L g y < c₀ * v then
    (cellAverage L f x * cellAverage L g y) ^ (1 / 4 : ℝ) else 0

theorem smallRatioCenterPotential_le (L : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {u v c₀ K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hcapf : ∀ x, cellAverage L f x ≤ K * u)
    (hcapg : ∀ y, cellAverage L g y ≤ K * v)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) (x y : G) :
    smallRatioCenterPotential L f g u v c₀ x y ≤ (u * v) ^ (1 / 4 : ℝ) / 2 := by
  classical
  unfold smallRatioCenterPotential
  split_ifs with hsmall
  · apply small_ratio_quarter_potential_le_either
      (cellAverage_nonneg L f hf x) (cellAverage_nonneg L g hg y)
      hu hv hc₀ hK (hcapf x) (hcapg y) _ hfactor
    exact hsmall.imp le_of_lt le_of_lt
  · positivity

theorem expect_smallRatioCenterPotential_le (B L : Finset G) (hB : B.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {u v c₀ K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hcapf : ∀ x, cellAverage L f x ≤ K * u)
    (hcapg : ∀ y, cellAverage L g y ≤ K * v)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    (𝔼 x ∈ B, 𝔼 y ∈ B, smallRatioCenterPotential L f g u v c₀ x y) ≤
      (u * v) ^ (1 / 4 : ℝ) / 2 := by
  calc
    _ ≤ 𝔼 _x ∈ B, 𝔼 _y ∈ B, (u * v) ^ (1 / 4 : ℝ) / 2 := by
      apply Finset.expect_le_expect
      intro x _
      apply Finset.expect_le_expect
      intro y _
      exact smallRatioCenterPotential_le L f g hf hg hu hv hc₀ hK hcapf hcapg hfactor x y
    _ = _ := by rw [Finset.expect_const hB, Finset.expect_const hB]

theorem small_ratio_matched_potential [Fintype G] [DecidableEq G]
    (L S C : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hgsupport : ∀ x, x ∉ L → g x = 0)
    {u v c₀ K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hcapf : (𝔼 x ∈ L, f x) ≤ K * u) (hcapg : (𝔼 x ∈ L, g x) ≤ K * v)
    (hsmall : (𝔼 x ∈ L, f x) ≤ c₀ * u ∨ (𝔼 x ∈ L, g x) ≤ c₀ * v)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    (𝔼 z ∈ matchedCellSpace L S,
        (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
      ((𝔼 x ∈ L, f x) * (𝔼 x ∈ L, g x)) ^ (1 / 4 : ℝ) ∧
    (𝔼 z ∈ matchedCellSpace L S,
        (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
      (u * v) ^ (1 / 4 : ℝ) / 2 := by
  have hbase := matched_cell_potential_le L S C hL hS hC f g hf hg hfsupport hgsupport
  have hlocal := small_ratio_quarter_potential_le_either
    (Finset.expect_nonneg (fun x _ => hf x)) (Finset.expect_nonneg (fun x _ => hg x))
    hu hv hc₀ hK hcapf hcapg hsmall hfactor
  exact ⟨hbase, hbase.trans hlocal⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedChildBound
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem active_center_integral_le
    (Z : Finset (G × G)) (L S : Finset G) (a f g : G → ℝ) (origin : G)
    (shape : G × G → Finset G) (active : G × G → Bool) {T : ℝ}
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hchild : ∀ z ∈ Z, active z = true → CellBilinearBound (shape z) a T) :
    (𝔼 z ∈ Z, if active z = true then
      centerChildIntegral L S (fun r => a (origin + r)) f g z (shape z) else 0) ≤
      T * (𝔼 z ∈ Z, if active z = true then centerChildPotential L S f g z (shape z) else 0) := by
  calc
    _ ≤ 𝔼 z ∈ Z, T * (if active z = true then centerChildPotential L S f g z (shape z) else 0) := by
      apply Finset.expect_le_expect
      intro z hz
      by_cases ha : active z = true
      · simpa only [ite_eq_left ha] using
          centerChildIntegral_le_of_cellBilinearBound L S (shape z) a f g origin z (hchild z hz ha) hf hg
      · simp only [ite_eq_right ha, mul_zero, le_refl]
    _ = _ := (Finset.mul_expect _ _ T).symm

theorem parent_bound_of_selected_children
    (Z : Finset (G × G)) (L S : Finset G) (a f g : G → ℝ) (origin : G)
    (shape : G × G → Finset G) (active : G × G → Bool)
    {parent T rho Phi error : ℝ} (hT : 0 ≤ T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hchild : ∀ z ∈ Z, active z = true → CellBilinearBound (shape z) a T)
    (hpotential : (𝔼 z ∈ Z, if active z = true then centerChildPotential L S f g z (shape z) else 0) ≤
      rho * Phi)
    (hparent : parent ≤ (𝔼 z ∈ Z, if active z = true then
      centerChildIntegral L S (fun r => a (origin + r)) f g z (shape z) else 0) + error) :
    parent ≤ T * rho * Phi + error := by
  have hsum := active_center_integral_le Z L S a f g origin shape active hf hg hchild
  calc
    _ ≤ T * (𝔼 z ∈ Z, if active z = true then centerChildPotential L S f g z (shape z) else 0) + error :=
      hparent.trans (add_le_add hsum le_rfl)
    _ ≤ T * (rho * Phi) + error := add_le_add (mul_le_mul_of_nonneg_left hpotential hT) le_rfl
    _ = _ := by rw [mul_assoc]

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerAffineRemainder
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem exists_integer_affine_remainder {I : Type*}
    (P : MvPolynomial I ℤ) (r : I → ℤ) (a : ℤ) :
    ∃ Q : MvPolynomial I ℤ,
      aeval (fun i => C (r i) + C a * X i) P = C (eval r P) + C a * Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add P S hP hS =>
    obtain ⟨Q, hQ⟩ := hP
    obtain ⟨T, hT⟩ := hS
    refine ⟨Q + T, ?_⟩
    simp only [map_add, hQ, hT]
    ring
  | mul_X P i hP =>
    obtain ⟨Q, hQ⟩ := hP
    refine ⟨Q * (C (r i) + C a * X i) + C (eval r P) * X i, ?_⟩
    simp only [map_mul, aeval_X, eval_X, hQ]
    ring

theorem exists_integer_affine_remainder_degree {I : Type*}
    (P : MvPolynomial I ℤ) (r : I → ℤ) {a : ℤ} (ha : a ≠ 0) :
    ∃ Q : MvPolynomial I ℤ,
      aeval (fun i => C (r i) + C a * X i) P = C (eval r P) + C a * Q ∧
      Q.totalDegree ≤ P.totalDegree := by
  obtain ⟨Q, hQ⟩ := exists_integer_affine_remainder P r a
  refine ⟨Q, hQ, ?_⟩
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hCa : (C a : MvPolynomial I ℤ) ≠ 0 := by simpa using ha
  have hprod : C a * Q = aeval (fun i => C (r i) + C a * X i) P - C (eval r P) := by
    rw [hQ]
    ring
  have hdeg : (aeval (fun i => C (r i) + C a * X i) P).totalDegree ≤ P.totalDegree := by
    have hf (i : I) : (C (r i) + C a * X i).totalDegree ≤ 1 := by
      apply (totalDegree_add _ _).trans
      simp only [max_le_iff, totalDegree_C]
      refine ⟨by omega, ?_⟩
      simpa only [totalDegree_C, totalDegree_X, zero_add] using totalDegree_mul (C a) (X i)
    simpa only [Nat.mul_one] using aeval_polynomial_totalDegree_le P _ le_rfl hf
  have hbound := (totalDegree_sub_C_le (aeval (fun i => C (r i) + C a * X i) P)
    (eval r P)).trans hdeg
  rwa [← hprod, totalDegree_mul_of_isDomain hCa hQ0, totalDegree_C, zero_add] at hbound

theorem integer_affine_remainder_eval {I : Type*}
    (P Q : MvPolynomial I ℤ) (r : I → ℤ) (a : ℤ)
    (hQ : aeval (fun i => C (r i) + C a * X i) P = C (eval r P) + C a * Q)
    (x : I → ℤ) : eval (fun i => r i + a * x i) P = eval r P + a * eval x Q := by
  have he := congrArg (aeval (R := ℤ) x) hQ
  rw [comp_aeval_apply] at he
  simpa only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply, aeval_eq_eval] using he

theorem exists_rational_affine_integer_remainder {I J : Type*} [Fintype J]
    (P : MvPolynomial I ℤ) (e : J → ℚ) {H : ℕ}
    (he : ∀ i, RationalHeightLE (e i) H) :
    ∃ d : ℕ, 0 < d ∧ d ≤ H ^ Fintype.card J ∧
      ∀ D : ℕ, 0 < D → ∀ r : I → ℤ, ∃ Q : J → MvPolynomial I ℤ,
        (∀ i, (Q i).totalDegree ≤ P.totalDegree) ∧
        ∀ (x : I → ℤ) (i : J),
          (eval (fun j => r j + (D * d : ℕ) * x j) P : ℝ) / D * (e i : ℝ) =
            (eval r P : ℝ) / D * (e i : ℝ) + (eval x (Q i) : ℝ) := by
  classical
  obtain ⟨d, hd, hdH, z, hz, _⟩ := exists_bounded_integer_array e he
  refine ⟨d, hd, hdH, ?_⟩
  intro D hD r
  have ha : ((D * d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hD hd).ne'
  obtain ⟨Q, hQ, hdegree⟩ := exists_integer_affine_remainder_degree P r ha
  refine ⟨fun i => C (z i) * Q, ?_, ?_⟩
  · intro i
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hdegree)
  · intro x i
    have hvalue := integer_affine_remainder_eval P Q r ((D * d : ℕ) : ℤ) hQ x
    have hvalueR : (eval (fun j => r j + (D * d : ℕ) * x j) P : ℝ) =
        (eval r P : ℝ) + (D : ℝ) * d * (eval x Q : ℝ) := by exact_mod_cast hvalue
    have hzi : (z i : ℝ) = (d : ℝ) * (e i : ℝ) := by
      exact_mod_cast hz i
    rw [hvalueR, map_mul, eval_C, Int.cast_mul, hzi]
    have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntegerPolynomialDenominatorGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

theorem integerPolynomial_coefficientGrid (I : MvPolynomial σ ℤ) (q : ℕ) :
    (fun α => (map (Int.castRingHom ℚ) I).coeff α) ∈ denominatorGrid q := by
  refine ⟨fun α => (q : ℤ) * I.coeff α, fun α => ?_⟩
  change (q : ℚ) * (map (Int.castRingHom ℚ) I).coeff α = _
  simp only [coeff_map, Int.cast_mul, Int.cast_natCast]
  rfl

theorem add_integerPolynomial_coefficientGrid (R : MvPolynomial σ ℚ)
    (I : MvPolynomial σ ℤ) (q : ℕ)
    (hR : (fun α => R.coeff α) ∈ denominatorGrid q) :
    (fun α => (R + map (Int.castRingHom ℚ) I).coeff α) ∈ denominatorGrid q := by
  obtain ⟨z, hz⟩ := hR
  refine ⟨fun α => z α + (q : ℤ) * I.coeff α, fun α => ?_⟩
  change (q : ℚ) * (R + map (Int.castRingHom ℚ) I).coeff α = _
  have hα : (q : ℚ) * R.coeff α = (z α : ℚ) := hz α
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, mul_add, hα]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IndependentProductPMFSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem independentProductPMF_sum {A B X : Type*} [Fintype A] [Fintype B]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : A ⊕ B → PMF X) :
    independentProductPMF p =
      (independentProductPMF (fun a => p (Sum.inl a))).bind (fun a =>
        (independentProductPMF (fun b => p (Sum.inr b))).map (Sum.elim a)) := by
  ext z
  have hz : Sum.elim (fun a => z (Sum.inl a)) (fun b => z (Sum.inr b)) = z := by
    funext q
    cases q <;> rfl
  have hinj (a : A → X) : Function.Injective (Sum.elim a : (B → X) → A ⊕ B → X) := by
    intro x y h
    funext b
    exact congrFun h (Sum.inr b)
  rw [PMF.bind_apply, tsum_eq_single (fun a => z (Sum.inl a))]
  · have hm := pmf_map_injective_at (independentProductPMF (fun b => p (Sum.inr b)))
      (Sum.elim (fun a => z (Sum.inl a))) (hinj (fun a => z (Sum.inl a)))
      (fun b => z (Sum.inr b))
    rw [hz] at hm
    rw [hm]
    simp only [independentProductPMF_apply, Fintype.prod_sum_type]
  · intro a ha
    have hr : z ∉ Set.range (Sum.elim a : (B → X) → A ⊕ B → X) := by
      rintro ⟨b, he⟩
      apply ha
      funext i
      exact congrFun he (Sum.inl i)
    rw [pmf_map_zero_off_range _ _ _ hr, mul_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexDiagonalVolumeIntegral
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem map_volume_positive_diagonal (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Measure.map (fun v : ι → ℝ => fun i => a i * v i) volume =
      ENNReal.ofReal (∏ i, a i)⁻¹ • volume := by
  classical
  have hp : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => ha i)
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (coordinateScaleEquiv a (fun i => (ha i).ne')).isUnit_det'.ne_zero
  rw [diagonalDensityTransport_det] at h
  change Measure.map (fun v : ι → ℝ => fun i => a i * v i) volume =
    ENNReal.ofReal |(∏ i, a i)⁻¹| • volume at h
  simpa only [abs_of_pos (inv_pos.mpr hp)] using h

theorem map_volume_positive_diagonal_normalize (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Measure.map (fun v : ι → ℝ => fun i => v i / a i) volume =
      ENNReal.ofReal (∏ i, a i) • volume := by
  classical
  have h := map_volume_positive_diagonal (fun i => (a i)⁻¹)
    (fun i => inv_pos.mpr (ha i))
  simpa only [Finset.prod_inv_distrib, inv_inv, div_eq_mul_inv, mul_comm] using h

theorem complex_integral_comp_positive_diagonal (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (f : (ι → ℝ) → ℂ) :
    (∫ v : ι → ℝ, f (fun i => a i * v i)) =
      ((∏ i, a i : ℝ) : ℂ)⁻¹ * ∫ v : ι → ℝ, f v := by
  classical
  let A := (coordinateScaleEquiv a (fun i => (ha i).ne')).toContinuousLinearEquiv
  have h := A.toHomeomorph.measurableEmbedding.integral_map (μ := volume) f
  change (∫ v : ι → ℝ, f v ∂Measure.map (fun v : ι → ℝ => fun i => a i * v i) volume) =
    ∫ v : ι → ℝ, f (fun i => a i * v i) at h
  rw [map_volume_positive_diagonal a ha, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Finset.prod_nonneg (fun i _ => (ha i).le)))] at h
  simpa only [Complex.real_smul, Complex.ofReal_inv] using h.symm

theorem complex_integral_eq_positive_diagonal (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (f : (ι → ℝ) → ℂ) :
    (∫ v : ι → ℝ, f v) = ((∏ i, a i : ℝ) : ℂ) * ∫ v : ι → ℝ, f (fun i => a i * v i) := by
  classical
  have hp : ((∏ i, a i : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos (fun i _ => ha i)).ne'
  rw [complex_integral_comp_positive_diagonal a ha, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem complex_integral_comp_positive_diagonal_normalize
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (f : (ι → ℝ) → ℂ) :
    (∫ v : ι → ℝ, f (fun i => v i / a i)) = ((∏ i, a i : ℝ) : ℂ) * ∫ v : ι → ℝ, f v := by
  classical
  have h := complex_integral_comp_positive_diagonal (fun i => (a i)⁻¹)
    (fun i => inv_pos.mpr (ha i)) f
  simpa only [Finset.prod_inv_distrib, Complex.ofReal_inv, inv_inv,
    div_eq_mul_inv, mul_comm] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedBoundaryPartition
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

def eraseOrderedFace
    {k r : ℕ} (e : OrderedFace k r) (i : Fin r) :
    OrderedFace k (r - 1) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
      exact (Fin.succAboveOrderEmb i).trans e

@[simp]
theorem orderedFaceTuple_eraseOrderedFace
    {G : Type*} {k r : ℕ}
    (e : OrderedFace k r) (i : Fin r)
    (x : Fin k → G) :
    orderedFaceTuple (eraseOrderedFace e i) x =
      eraseCoordinate i (orderedFaceTuple e x) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
      rfl

theorem exists_orderedCoface
    {k r : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (g : OrderedFace k (r - 1)) :
    ∃ e : OrderedFace k r, ∃ i : Fin r,
      eraseOrderedFace e i = g := by
  classical
  cases r with
  | zero => omega
  | succ n =>
      let s : Finset (Fin k) :=
        Finset.univ.map g.toEmbedding
      have hs : s.card = n := by
        rw [show s.card =
            (Finset.univ :
              Finset (Fin (n + 1 - 1))).card by
          exact Finset.card_map g.toEmbedding]
        exact Fintype.card_fin n
      have hnk : n < k := by
        omega
      have hs_ne_univ : s ≠ Finset.univ := by
        intro h
        have : n = k := by
          calc
            n = s.card := hs.symm
            _ = Finset.univ.card := congrArg Finset.card h
            _ = k := by simp
        omega
      obtain ⟨v, hv⟩ :
          ∃ v : Fin k, v ∉ s := by
        by_contra h
        push Not at h
        exact hs_ne_univ (Finset.eq_univ_of_forall h)
      let t : Finset (Fin k) := insert v s
      have ht : t.card = n + 1 := by
        simp [t, hv, hs]
      let e : OrderedFace k (n + 1) :=
        t.orderEmbOfFin ht
      have hv_t : v ∈ t := by
        simp [t]
      let vInT : t := ⟨v, hv_t⟩
      let i : Fin (n + 1) :=
        (t.orderIsoOfFin ht).symm vInT
      have hei : e i = v := by
        change
          t.orderEmbOfFin ht
              ((t.orderIsoOfFin ht).symm vInT) =
            v
        rw [← Finset.coe_orderIsoOfFin_apply]
        simp [vInT]
      have herase_mem :
          ∀ q, eraseOrderedFace e i q ∈ s := by
        intro q
        have htmem :
            e (i.succAbove q) ∈ t := by
          exact t.orderEmbOfFin_mem ht (i.succAbove q)
        have hne :
            e (i.succAbove q) ≠ v := by
          intro h
          have heq :
              e (i.succAbove q) = e i :=
            h.trans hei.symm
          exact
            (i.succAbove_ne q)
              (e.injective heq)
        change e (i.succAbove q) ∈ s
        have hor : e (i.succAbove q) = v ∨
            e (i.succAbove q) ∈ s := by
          simpa [t] using htmem
        exact hor.resolve_left hne
      have herase :
          eraseOrderedFace e i =
            s.orderEmbOfFin hs :=
        Finset.orderEmbOfFin_unique' hs herase_mem
      have hg :
          g = s.orderEmbOfFin hs := by
        apply Finset.orderEmbOfFin_unique' hs
        intro q
        exact Finset.mem_map.mpr
          ⟨q, Finset.mem_univ _, rfl⟩
      exact ⟨e, i, herase.trans hg.symm⟩

namespace OrderedPattern

noncomputable def deletionCylinder
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1))
    (e : OrderedFace k r) (i : Fin r) :
    Finset (Fin r → G) := by
  classical
  exact Finset.univ.filter fun y =>
    eraseCoordinate i y ∈ D (eraseOrderedFace e i)

@[simp]
theorem mem_deletionCylinder
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1))
    (e : OrderedFace k r) (i : Fin r)
    (y : Fin r → G) :
    y ∈ deletionCylinder D e i ↔
      eraseCoordinate i y ∈
        D (eraseOrderedFace e i) := by
  simp [deletionCylinder]

theorem card_deletionCylinder
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1))
    (e : OrderedFace k r) (i : Fin r) :
    (deletionCylinder D e i).card =
      Fintype.card G *
        (D (eraseOrderedFace e i)).card := by
  classical
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
      change DeletionFamily (G := G) k n at D
      let S : (j : Fin (n + 1)) → Finset G :=
        fun _ => Finset.univ
      have h :=
        Finset.card_insertNthEquiv_filter_piFinset
          (S := S) (p := i)
          (P := fun z =>
            z ∈ D (eraseOrderedFace e i))
      simp only [S, Fin.removeNth_fun_const,
        Fintype.piFinset_univ] at h
      simp only [Finset.filter_univ_mem] at h
      have hcylinder :
          deletionCylinder D e i =
            Finset.univ.filter fun x :
                Fin (n + 1) → G =>
              Fin.removeNth i x ∈
                D (eraseOrderedFace e i) := by
        ext x
        simp [eraseCoordinate_eq_removeNth]
      rw [hcylinder]
      exact h

noncomputable def liftLowerDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1)) :
    DeletionFamily (G := G) k r := by
  classical
  exact fun e =>
    Finset.univ.biUnion fun i =>
      deletionCylinder D e i

@[simp]
theorem mem_liftLowerDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1))
    (e : OrderedFace k r) (y : Fin r → G) :
    y ∈ liftLowerDeletion D e ↔
      ∃ i : Fin r,
        eraseCoordinate i y ∈
          D (eraseOrderedFace e i) := by
  classical
  simp [liftLowerDeletion]

theorem card_liftLowerDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1))
    (e : OrderedFace k r) :
    (liftLowerDeletion D e).card ≤
      ∑ i : Fin r,
        (deletionCylinder D e i).card := by
  classical
  exact Finset.card_biUnion_le

theorem deletionCylinder_density_eq
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1))
    (e : OrderedFace k r) (i : Fin r) :
    ((deletionCylinder D e i).card : ℝ) /
        Fintype.card (Fin r → G) =
      faceDeletionDensity D
        (eraseOrderedFace e i) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
      change DeletionFamily (G := G) k n at D
      rw [card_deletionCylinder]
      unfold faceDeletionDensity
      simp only [Fintype.card_fun, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow]
      have hG : (0 : ℝ) <
          Fintype.card G := by
        positivity
      rw [pow_succ]
      field_simp [ne_of_gt hG]
      simp

theorem faceDeletionDensity_liftLowerDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (D : DeletionFamily (G := G) k (r - 1))
    {δ : ℝ}
    (hD : ∀ g, faceDeletionDensity D g ≤ δ)
    (e : OrderedFace k r) :
    faceDeletionDensity (liftLowerDeletion D) e ≤
      (r : ℝ) * δ := by
  unfold faceDeletionDensity
  have hdenom :
      (0 : ℝ) <
        Fintype.card (Fin r → G) := by
    positivity
  calc
    ((liftLowerDeletion D e).card : ℝ) /
          Fintype.card (Fin r → G) ≤
        (∑ i : Fin r,
          (deletionCylinder D e i).card : ℕ) /
            Fintype.card (Fin r → G) := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast card_liftLowerDeletion_le D e
      · exact hdenom.le
    _ =
        ∑ i : Fin r,
          ((deletionCylinder D e i).card : ℝ) /
            Fintype.card (Fin r → G) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ =
        ∑ i : Fin r,
          faceDeletionDensity D
            (eraseOrderedFace e i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact deletionCylinder_density_eq D e i
    _ ≤ ∑ _i : Fin r, δ := by
      apply Finset.sum_le_sum
      intro i _hi
      exact hD (eraseOrderedFace e i)
    _ = (r : ℝ) * δ := by
      simp

noncomputable def unionDeletion
    {ι G : Type*} [Fintype ι]
    [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : ι → DeletionFamily (G := G) k r) :
    DeletionFamily (G := G) k r := by
  classical
  exact fun e =>
    Finset.univ.biUnion fun t => D t e

@[simp]
theorem mem_unionDeletion
    {ι G : Type*} [Fintype ι]
    [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (D : ι → DeletionFamily (G := G) k r)
    (e : OrderedFace k r) (y : Fin r → G) :
    y ∈ unionDeletion D e ↔
      ∃ t : ι, y ∈ D t e := by
  classical
  simp [unionDeletion]

theorem faceDeletionDensity_unionDeletion_le
    {ι G : Type*} [Fintype ι]
    [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (D : ι → DeletionFamily (G := G) k r)
    (e : OrderedFace k r) :
    faceDeletionDensity (unionDeletion D) e ≤
      ∑ t : ι, faceDeletionDensity (D t) e := by
  unfold faceDeletionDensity unionDeletion
  have hdenom :
      (0 : ℝ) <
        Fintype.card (Fin r → G) := by
    positivity
  calc
    (((Finset.univ.biUnion fun t => D t e).card : ℕ) : ℝ) /
          Fintype.card (Fin r → G) ≤
        (∑ t : ι, (D t e).card : ℕ) /
          Fintype.card (Fin r → G) := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast (Finset.card_biUnion_le :
          (Finset.univ.biUnion fun t => D t e).card ≤
            ∑ t : ι, (D t e).card)
      · exact hdenom.le
    _ =
        ∑ t : ι,
          ((D t e).card : ℝ) /
            Fintype.card (Fin r → G) := by
      rw [Nat.cast_sum, Finset.sum_div]

theorem toWeighted_edgeWeight_zeroOne
    {G : Type*} {k r : ℕ}
    (H : OrderedPattern G k r)
    (e : OrderedFace k r) :
    IsZeroOneValued (H.toWeighted.edgeWeight e) := by
  intro y
  classical
  by_cases hy : H.edge e y
  · right
    simp [OrderedPattern.toWeighted, hy]
  · left
    simp [OrderedPattern.toWeighted, hy]

noncomputable def lowStructuredDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    (S : OrderedRegularitySystem G k r)
    (τ : ℝ) :
    DeletionFamily (G := G) k r :=
  fun e =>
    (S e).lowStructuredOneFinset
      (H.toWeighted.edgeWeight e) τ

@[simp]
theorem mem_lowStructuredDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    (S : OrderedRegularitySystem G k r)
    (τ : ℝ) (e : OrderedFace k r)
    (y : Fin r → G) :
    y ∈ lowStructuredDeletion H S τ e ↔
      H.toWeighted.edgeWeight e y = 1 ∧
        (S e).structured
          (H.toWeighted.edgeWeight e) y < τ := by
  exact
    (S e).mem_lowStructuredOneFinset
      (H.toWeighted.edgeWeight e) τ y

theorem faceDeletionDensity_lowStructuredDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    (S : OrderedRegularitySystem G k r)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (e : OrderedFace k r) :
    faceDeletionDensity
        (lowStructuredDeletion H S τ) e ≤ τ := by
  have hmean :=
    (S e).mean_indicator_lowStructuredOneFinset_le
      (H.toWeighted_edgeWeight_zeroOne e) hτ
  rw [mean_finsetIndicator] at hmean
  exact hmean

theorem regularized_edgeWeight_ge_of_not_mem_lowDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    (S : OrderedRegularitySystem G k r)
    (τ : ℝ) (e : OrderedFace k r)
    (y : Fin r → G)
    (hy : H.edge e y)
    (hnot : y ∉ lowStructuredDeletion H S τ e) :
    τ ≤
      (regularizedOrderedPattern H.toWeighted S).edgeWeight e y := by
  have hone :
      H.toWeighted.edgeWeight e y = 1 := by
    classical
    simp [OrderedPattern.toWeighted, hy]
  have hnotlt :
      ¬(S e).structured
          (H.toWeighted.edgeWeight e) y < τ := by
    intro hlt
    exact hnot
      ((mem_lowStructuredDeletion H S τ e y).2
        ⟨hone, hlt⟩)
  exact not_lt.mp hnotlt

theorem lowerCover_lifts
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (hr : 0 < r) (hrk : r ≤ k)
    (L : OrderedPattern G k (r - 1))
    (D : DeletionFamily (G := G) k (r - 1))
    (hcover : L.IsCover D)
    {x : Fin k → G}
    (hx : L.IsOccurrence x) :
    ∃ e : OrderedFace k r,
      orderedFaceTuple e x ∈
        liftLowerDeletion D e := by
  classical
  have hxfinset : x ∈ L.occurrenceFinset := by
    exact (L.mem_occurrenceFinset x).2 hx
  obtain ⟨g, hg⟩ := hcover x hxfinset
  obtain ⟨e, i, hei⟩ :=
    exists_orderedCoface hr hrk g
  refine ⟨e, (mem_liftLowerDeletion D e _).2
    ⟨i, ?_⟩⟩
  rw [← hei] at hg
  simpa using hg

end OrderedPattern

namespace GeneratedOrderedPatternRegularization

def IsInAtomBranch
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (a : R.TopAtomChoice)
    (w : R.BranchSystem)
    (x : Fin k → G) : Prop :=
  ∀ e i,
    eraseCoordinate i (orderedFaceTuple e x) ∈
      lowerGeneratorCell (R.generators e)
        ((R.state e).partition.representative (a e))
        (w e) i

noncomputable def lowerCellPattern
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (a : R.TopAtomChoice)
    (w : R.BranchSystem) :
    OrderedPattern G k (r - 1) where
  edge g z :=
    ∀ (e : OrderedFace k r) (i : Fin r),
      eraseOrderedFace e i = g →
        z ∈ lowerGeneratorCell (R.generators e)
          ((R.state e).partition.representative (a e))
          (w e) i

theorem lowerCellPattern_isOccurrence_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (a : R.TopAtomChoice)
    (w : R.BranchSystem)
    (x : Fin k → G) :
    (R.lowerCellPattern a w).IsOccurrence x ↔
      R.IsInAtomBranch a w x := by
  constructor
  · intro hocc e i
    have h :=
      hocc (eraseOrderedFace e i) e i rfl
    simpa using h
  · intro hcell g e i hsubface
    rw [← hsubface]
    simpa using hcell e i

theorem mem_all_topAtoms_iff_exists_branchSystem
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r)
    (a : R.TopAtomChoice)
    (x : Fin k → G) :
    (∀ e, orderedFaceTuple e x ∈ (a e).1) ↔
      ∃ w : R.BranchSystem,
        R.IsInAtomBranch a w x := by
  classical
  constructor
  · intro hmem
    have he (e : OrderedFace k r) :
        ∃ w : GeneratorBranch (R.generators e),
          ∀ i,
            eraseCoordinate i
                (orderedFaceTuple e x) ∈
              lowerGeneratorCell (R.generators e)
                ((R.state e).partition.representative
                  (a e)) w i := by
      apply
        (R.mem_state_part_iff_exists_lowerGeneratorCells
          hr e _ _).1
      rw [(R.state e).partition.part_representative]
      exact hmem e
    choose w hw using he
    exact ⟨w, fun e i => hw e i⟩
  · rintro ⟨w, hcell⟩
    intro e
    have h :=
      (R.mem_state_part_iff_exists_lowerGeneratorCells
        hr e _ _).2 ⟨w e, hcell e⟩
    rw [(R.state e).partition.part_representative] at h
    exact h

noncomputable def atomEdgeWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (a : R.TopAtomChoice)
    (e : OrderedFace k r) : ℝ :=
  (regularizedOrderedPattern H R.state).edgeWeight e
    ((R.state e).partition.representative (a e))

theorem regularized_edgeWeight_eq_atomEdgeWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (a : R.TopAtomChoice)
    (e : OrderedFace k r)
    (x : Fin k → G)
    (hmem : orderedFaceTuple e x ∈ (a e).1) :
    (regularizedOrderedPattern H R.state).edgeWeight e
        (orderedFaceTuple e x) =
      R.atomEdgeWeight a e := by
  unfold atomEdgeWeight
  apply conditionalMean_eq_of_mem_part
  rw [(R.state e).partition.part_representative]
  exact hmem

theorem regularized_patternWeight_eq_prod_atomEdgeWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (a : R.TopAtomChoice)
    (x : Fin k → G)
    (hmem : ∀ e, orderedFaceTuple e x ∈ (a e).1) :
    (regularizedOrderedPattern H R.state).patternWeight x =
      ∏ e : OrderedFace k r,
        R.atomEdgeWeight a e := by
  apply Finset.prod_congr rfl
  intro e _he
  exact R.regularized_edgeWeight_eq_atomEdgeWeight
    a e x (hmem e)

def IsHeavy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (τ : ℝ) (a : R.TopAtomChoice) : Prop :=
  ∀ e, τ ≤ R.atomEdgeWeight a e

abbrev CellIndex
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε) :=
  R.TopAtomChoice × R.BranchSystem

@[simp]
theorem card_cellIndex
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε) :
    Fintype.card R.CellIndex =
      Fintype.card R.TopAtomChoice *
        Fintype.card R.BranchSystem := by
  simp [CellIndex]

theorem card_cellIndex_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r) :
    Fintype.card R.CellIndex ≤
      (∏ e : OrderedFace k r,
        2 ^ R.stepIndex e) *
      ∏ e : OrderedFace k r,
        r ^ R.stepIndex e := by
  rw [R.card_cellIndex]
  exact Nat.mul_le_mul
    R.card_topAtomChoice_le
    (R.card_branchSystem_le hr)

theorem pow_le_regularized_patternWeight_of_lowerCellOccurrence
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε τ : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hr : 0 < r) (hτ : 0 ≤ τ)
    (a : R.TopAtomChoice) (ha : R.IsHeavy τ a)
    (w : R.BranchSystem)
    {x : Fin k → G}
    (hx : (R.lowerCellPattern a w).IsOccurrence x) :
    τ ^ Fintype.card (OrderedFace k r) ≤
      (regularizedOrderedPattern H R.state).patternWeight x := by
  have hcell :
      R.IsInAtomBranch a w x :=
    (R.lowerCellPattern_isOccurrence_iff a w x).1 hx
  have hmem :
      ∀ e, orderedFaceTuple e x ∈ (a e).1 :=
    (R.mem_all_topAtoms_iff_exists_branchSystem
      hr a x).2 ⟨w, hcell⟩
  rw [R.regularized_patternWeight_eq_prod_atomEdgeWeight
    a x hmem]
  have hprod :
      (∏ _e : OrderedFace k r, τ) ≤
        ∏ e : OrderedFace k r,
          R.atomEdgeWeight a e := by
    apply Finset.prod_le_prod₀
    · intro e _he
      exact hτ
    · intro e _he
      exact ha e
  simpa using hprod

theorem pow_mul_lowerCellPattern_weight_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε τ : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hH : H.EdgeWeightsInUnitInterval)
    (hr : 0 < r) (hτ : 0 ≤ τ)
    (a : R.TopAtomChoice) (ha : R.IsHeavy τ a)
    (w : R.BranchSystem)
    (x : Fin k → G) :
    τ ^ Fintype.card (OrderedFace k r) *
        (R.lowerCellPattern a w).toWeighted.patternWeight x ≤
      (regularizedOrderedPattern H R.state).patternWeight x := by
  classical
  by_cases hx : (R.lowerCellPattern a w).IsOccurrence x
  · rw [(R.lowerCellPattern a w).toWeighted_patternWeight_of_occurrence
      hx, mul_one]
    exact
      R.pow_le_regularized_patternWeight_of_lowerCellOccurrence
        hr hτ a ha w hx
  · rw [(R.lowerCellPattern a w).toWeighted_patternWeight_of_not_occurrence
      hx, mul_zero]
    exact
      (regularizedOrderedPattern H R.state).patternWeight_nonneg
        (fun e y =>
          ((regularizedOrderedPattern_unitInterval hH R.state)
            e y).1) x

theorem pow_mul_lowerCellPattern_count_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε τ : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hH : H.EdgeWeightsInUnitInterval)
    (hr : 0 < r) (hτ : 0 ≤ τ)
    (a : R.TopAtomChoice) (ha : R.IsHeavy τ a)
    (w : R.BranchSystem) :
    τ ^ Fintype.card (OrderedFace k r) *
        (R.lowerCellPattern a w).toWeighted.patternCount ≤
      (regularizedOrderedPattern H R.state).patternCount := by
  rw [WeightedOrderedPattern.patternCount,
    WeightedOrderedPattern.patternCount,
    ← mean_smul]
  exact mean_mono fun x =>
    R.pow_mul_lowerCellPattern_weight_le
      hH hr hτ a ha w x

theorem lowerCellPattern_count_lt_of_regularized_count_lt
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ} {H : WeightedOrderedPattern G k r}
    {ε τ c : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H ε)
    (hH : H.EdgeWeightsInUnitInterval)
    (hr : 0 < r) (hτ : 0 < τ)
    (a : R.TopAtomChoice) (ha : R.IsHeavy τ a)
    (w : R.BranchSystem)
    (hsmall :
      (regularizedOrderedPattern H R.state).patternCount <
        τ ^ Fintype.card (OrderedFace k r) * c) :
    (R.lowerCellPattern a w).toWeighted.patternCount < c := by
  have hscaled :
      τ ^ Fintype.card (OrderedFace k r) *
          (R.lowerCellPattern a w).toWeighted.patternCount <
        τ ^ Fintype.card (OrderedFace k r) * c :=
    lt_of_le_of_lt
      (R.pow_mul_lowerCellPattern_count_le
        hH hr hτ.le a ha w)
      hsmall
  exact
    lt_of_mul_lt_mul_left hscaled
      (pow_pos hτ
        (Fintype.card (OrderedFace k r))).le

theorem exists_generatedCellCover_of_activeLowerCellCounts
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    {η τ δ ξ cLower : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H.toWeighted η)
    (hr : 0 < r) (hrk : r ≤ k)
    (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (active : R.CellIndex → Prop)
    (exceptionalDeletion :
      OrderedPattern.DeletionFamily (G := G) k r)
    (hexceptionalDensity :
      ∀ e,
        OrderedPattern.faceDeletionDensity
          exceptionalDeletion e ≤ ξ)
    (hexceptionalCover :
      ∀ (a : R.TopAtomChoice) (w : R.BranchSystem)
          (x : Fin k → G),
        R.IsHeavy τ a →
        (R.lowerCellPattern a w).IsOccurrence x →
        ¬ active (a, w) →
          ∃ e,
            orderedFaceTuple e x ∈
              exceptionalDeletion e)
    (hcellSmall :
      ∀ a : R.TopAtomChoice,
        R.IsHeavy τ a →
          ∀ w : R.BranchSystem,
            active (a, w) →
            (R.lowerCellPattern a w).toWeighted.patternCount <
              cLower)
    (hremove :
      ∀ L : OrderedPattern G k (r - 1),
        L.toWeighted.patternCount < cLower →
          ∃ D : OrderedPattern.DeletionFamily
              (G := G) k (r - 1),
            L.IsCover D ∧
              ∀ g,
                OrderedPattern.faceDeletionDensity D g ≤ δ) :
    ∃ D : OrderedPattern.DeletionFamily
        (G := G) k r,
      H.IsCover D ∧
        ∀ e,
          OrderedPattern.faceDeletionDensity D e ≤
            τ +
              (Fintype.card R.CellIndex : ℝ) *
                (r : ℝ) * δ +
              ξ := by
  classical
  have hchoice (p : R.CellIndex) :
      ∃ D : OrderedPattern.DeletionFamily
          (G := G) k (r - 1),
        (R.IsHeavy τ p.1 →
          active p →
          (R.lowerCellPattern p.1 p.2).IsCover D) ∧
        ∀ g,
          OrderedPattern.faceDeletionDensity D g ≤ δ := by
    by_cases hp : R.IsHeavy τ p.1
    · by_cases hactive : active p
      · have hcount :
            (R.lowerCellPattern p.1 p.2).toWeighted.patternCount <
              cLower :=
          hcellSmall p.1 hp p.2 hactive
        obtain ⟨D, hcover, hdensity⟩ :=
          hremove (R.lowerCellPattern p.1 p.2) hcount
        exact ⟨D, fun _ _ => hcover, hdensity⟩
      · refine
          ⟨OrderedPattern.emptyDeletion k (r - 1),
            fun _ h => (hactive h).elim, fun g => ?_⟩
        rw [OrderedPattern.faceDeletionDensity_empty]
        exact hδ
    · refine
        ⟨OrderedPattern.emptyDeletion k (r - 1),
          fun hheavy _ => (hp hheavy).elim, fun g => ?_⟩
      rw [OrderedPattern.faceDeletionDensity_empty]
      exact hδ
  choose lowerDeletion hlower using hchoice
  let liftedCellDeletion :
      R.CellIndex →
        OrderedPattern.DeletionFamily (G := G) k r :=
    fun p =>
      OrderedPattern.liftLowerDeletion
        (lowerDeletion p)
  let cellDeletion :
      OrderedPattern.DeletionFamily (G := G) k r :=
    OrderedPattern.unionDeletion liftedCellDeletion
  let lowDeletion :
      OrderedPattern.DeletionFamily (G := G) k r :=
    OrderedPattern.lowStructuredDeletion
      H R.state τ
  let baseComponents :
      Bool →
        OrderedPattern.DeletionFamily (G := G) k r :=
    fun b => if b then cellDeletion else lowDeletion
  let baseDeletion :
      OrderedPattern.DeletionFamily (G := G) k r :=
    OrderedPattern.unionDeletion baseComponents
  let components :
      Bool →
        OrderedPattern.DeletionFamily (G := G) k r :=
    fun b =>
      if b then exceptionalDeletion else baseDeletion
  let totalDeletion :
      OrderedPattern.DeletionFamily (G := G) k r :=
    OrderedPattern.unionDeletion components
  have hcellDensity (e : OrderedFace k r) :
      OrderedPattern.faceDeletionDensity
          cellDeletion e ≤
        (Fintype.card R.CellIndex : ℝ) *
          (r : ℝ) * δ := by
    calc
      OrderedPattern.faceDeletionDensity
          cellDeletion e ≤
          ∑ p : R.CellIndex,
            OrderedPattern.faceDeletionDensity
              (liftedCellDeletion p) e := by
        exact
          OrderedPattern.faceDeletionDensity_unionDeletion_le
            liftedCellDeletion e
      _ ≤ ∑ _p : R.CellIndex, (r : ℝ) * δ := by
        apply Finset.sum_le_sum
        intro p _hp
        exact
          OrderedPattern.faceDeletionDensity_liftLowerDeletion_le
            (lowerDeletion p) (hlower p).2 e
      _ =
          (Fintype.card R.CellIndex : ℝ) *
            (r : ℝ) * δ := by
        simp
        ring
  have hbaseDensity (e : OrderedFace k r) :
      OrderedPattern.faceDeletionDensity
          baseDeletion e ≤
        τ +
          (Fintype.card R.CellIndex : ℝ) *
            (r : ℝ) * δ := by
    calc
      OrderedPattern.faceDeletionDensity
          baseDeletion e ≤
          ∑ b : Bool,
            OrderedPattern.faceDeletionDensity
              (baseComponents b) e := by
        exact
          OrderedPattern.faceDeletionDensity_unionDeletion_le
            baseComponents e
      _ =
          OrderedPattern.faceDeletionDensity lowDeletion e +
            OrderedPattern.faceDeletionDensity cellDeletion e := by
        simp [baseComponents]
        ring
      _ ≤
          τ +
            (Fintype.card R.CellIndex : ℝ) *
              (r : ℝ) * δ :=
        add_le_add
          (OrderedPattern.faceDeletionDensity_lowStructuredDeletion_le
            H R.state hτ.le e)
          (hcellDensity e)
  have htotalDensity (e : OrderedFace k r) :
      OrderedPattern.faceDeletionDensity
          totalDeletion e ≤
        τ +
          (Fintype.card R.CellIndex : ℝ) *
            (r : ℝ) * δ +
          ξ := by
    calc
      OrderedPattern.faceDeletionDensity
          totalDeletion e ≤
          ∑ b : Bool,
            OrderedPattern.faceDeletionDensity
              (components b) e := by
        exact
          OrderedPattern.faceDeletionDensity_unionDeletion_le
            components e
      _ =
          OrderedPattern.faceDeletionDensity baseDeletion e +
            OrderedPattern.faceDeletionDensity
              exceptionalDeletion e := by
        simp [components]
        ring
      _ ≤
          (τ +
            (Fintype.card R.CellIndex : ℝ) *
              (r : ℝ) * δ) +
            ξ :=
        add_le_add (hbaseDensity e)
          (hexceptionalDensity e)
  refine ⟨totalDeletion, ?_, htotalDensity⟩
  intro x hx
  have hxocc : H.IsOccurrence x :=
    (H.mem_occurrenceFinset x).1 hx
  by_cases hlow :
      ∃ e : OrderedFace k r,
        orderedFaceTuple e x ∈ lowDeletion e
  · obtain ⟨e, he⟩ := hlow
    have hbase :
        orderedFaceTuple e x ∈ baseDeletion e := by
      apply
        (OrderedPattern.mem_unionDeletion
          baseComponents e _).2
      refine ⟨false, ?_⟩
      simpa [baseComponents] using he
    refine ⟨e,
      (OrderedPattern.mem_unionDeletion
        components e _).2 ⟨false, ?_⟩⟩
    simpa [components] using hbase
  · push Not at hlow
    let a : R.TopAtomChoice :=
      R.topAtomChoiceOf x
    have ha : R.IsHeavy τ a := by
      intro e
      have hmem :
          orderedFaceTuple e x ∈ (a e).1 :=
        R.mem_topAtomChoiceOf x e
      rw [← R.regularized_edgeWeight_eq_atomEdgeWeight
        a e x hmem]
      exact
        OrderedPattern.regularized_edgeWeight_ge_of_not_mem_lowDeletion
          H R.state τ e (orderedFaceTuple e x)
          (hxocc e) (hlow e)
    have hbranch :
        ∃ w : R.BranchSystem,
          R.IsInAtomBranch a w x :=
      (R.mem_all_topAtoms_iff_exists_branchSystem
        hr a x).1
        (fun e => R.mem_topAtomChoiceOf x e)
    obtain ⟨w, hw⟩ := hbranch
    have hlowerOccurrence :
        (R.lowerCellPattern a w).IsOccurrence x :=
      (R.lowerCellPattern_isOccurrence_iff
        a w x).2 hw
    by_cases hactive : active (a, w)
    · have hlowerCover :
          (R.lowerCellPattern a w).IsCover
            (lowerDeletion (a, w)) :=
        (hlower (a, w)).1 ha hactive
      obtain ⟨e, he⟩ :=
        OrderedPattern.lowerCover_lifts
          hr hrk (R.lowerCellPattern a w)
          (lowerDeletion (a, w))
          hlowerCover hlowerOccurrence
      have hcell :
          orderedFaceTuple e x ∈ cellDeletion e := by
        apply
          (OrderedPattern.mem_unionDeletion
            liftedCellDeletion e _).2
        exact ⟨(a, w), he⟩
      have hbase :
          orderedFaceTuple e x ∈ baseDeletion e := by
        apply
          (OrderedPattern.mem_unionDeletion
            baseComponents e _).2
        refine ⟨true, ?_⟩
        simpa [baseComponents] using hcell
      refine ⟨e,
        (OrderedPattern.mem_unionDeletion
          components e _).2 ⟨false, ?_⟩⟩
      simpa [components] using hbase
    · obtain ⟨e, he⟩ :=
        hexceptionalCover a w x ha
          hlowerOccurrence hactive
      refine ⟨e,
        (OrderedPattern.mem_unionDeletion
          components e _).2 ⟨true, ?_⟩⟩
      simpa [components] using he

theorem exists_generatedCellCover_of_lowerCellCounts
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    {η τ δ cLower : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H.toWeighted η)
    (hr : 0 < r) (hrk : r ≤ k)
    (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (hcellSmall :
      ∀ a : R.TopAtomChoice,
        R.IsHeavy τ a →
          ∀ w : R.BranchSystem,
            (R.lowerCellPattern a w).toWeighted.patternCount <
              cLower)
    (hremove :
      ∀ L : OrderedPattern G k (r - 1),
        L.toWeighted.patternCount < cLower →
          ∃ D : OrderedPattern.DeletionFamily
              (G := G) k (r - 1),
            L.IsCover D ∧
              ∀ g,
                OrderedPattern.faceDeletionDensity D g ≤ δ) :
    ∃ D : OrderedPattern.DeletionFamily
        (G := G) k r,
      H.IsCover D ∧
        ∀ e,
          OrderedPattern.faceDeletionDensity D e ≤
            τ +
              (Fintype.card R.CellIndex : ℝ) *
                (r : ℝ) * δ := by
  simpa using
    R.exists_generatedCellCover_of_activeLowerCellCounts
      (ξ := 0) H hr hrk hτ hδ
      (fun _ => True)
      (OrderedPattern.emptyDeletion k r)
      (fun e => by
        rw [OrderedPattern.faceDeletionDensity_empty])
      (by
        intro a w x ha hx hnot
        exact (hnot trivial).elim)
      (by
        intro a ha w _hactive
        exact hcellSmall a ha w)
      hremove

theorem exists_generatedCellCover
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (H : OrderedPattern G k r)
    {η τ δ cLower : ℝ}
    (R : GeneratedOrderedPatternRegularization
      G k r H.toWeighted η)
    (hr : 0 < r) (hrk : r ≤ k)
    (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (hsmall :
      (regularizedOrderedPattern
          H.toWeighted R.state).patternCount <
        τ ^ Fintype.card (OrderedFace k r) *
          cLower)
    (hremove :
      ∀ L : OrderedPattern G k (r - 1),
        L.toWeighted.patternCount < cLower →
          ∃ D : OrderedPattern.DeletionFamily
              (G := G) k (r - 1),
            L.IsCover D ∧
              ∀ g,
                OrderedPattern.faceDeletionDensity D g ≤ δ) :
    ∃ D : OrderedPattern.DeletionFamily
        (G := G) k r,
      H.IsCover D ∧
        ∀ e,
          OrderedPattern.faceDeletionDensity D e ≤
            τ +
              (Fintype.card R.CellIndex : ℝ) *
                (r : ℝ) * δ := by
  apply R.exists_generatedCellCover_of_lowerCellCounts
    H hr hrk hτ hδ
  · intro a ha w
    exact
      R.lowerCellPattern_count_lt_of_regularized_count_lt
        H.toWeighted_unitInterval hr hτ
        a ha w hsmall
  · exact hremove

end GeneratedOrderedPatternRegularization

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def eraseBoundaryCoordinate
    {G : Type*} {j : ℕ}
    (i : Fin (j + 1)) (x : Fin (j + 1) → G) :
    Fin j → G :=
  fun q => x (i.succAbove q)

def eraseBoundaryFace
    {k j : ℕ}
    (e : OrderedFace k (j + 1)) (i : Fin (j + 1)) :
    OrderedFace k j :=
  (Fin.succAboveOrderEmb i).trans e

@[simp]
theorem orderedFaceTuple_eraseBoundaryFace
    {G : Type*} {k j : ℕ}
    (e : OrderedFace k (j + 1)) (i : Fin (j + 1))
    (x : Fin k → G) :
    orderedFaceTuple (eraseBoundaryFace e i) x =
      eraseBoundaryCoordinate i (orderedFaceTuple e x) :=
  rfl

abbrev OrderedFacePartitionSystem
    (G : Type*) [Fintype G] [DecidableEq G]
    (k j : ℕ) :=
  (e : OrderedFace k j) → FacePartition (Fin j → G)

def OrderedFacePartitionRefines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j) : Prop :=
  ∀ e, fine e ≤ coarse e

namespace OrderedFacePartitionRefines

theorem refl
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j) :
    OrderedFacePartitionRefines P P :=
  fun _ => le_rfl

theorem trans
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {P Q R : OrderedFacePartitionSystem G k j}
    (hPQ : OrderedFacePartitionRefines P Q)
    (hQR : OrderedFacePartitionRefines Q R) :
    OrderedFacePartitionRefines P R :=
  fun e => le_trans (hPQ e) (hQR e)

end OrderedFacePartitionRefines

def indiscreteOrderedFacePartitionSystem
    (G : Type*) [Fintype G] [DecidableEq G]
    (k j : ℕ) :
    OrderedFacePartitionSystem G k j :=
  fun _ => FacePartition.indiscrete

def orderedImmediateBoundaryPartition
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1)) (i : Fin (j + 1)) :
    FacePartition (Fin (j + 1) → G) :=
  FacePartition.pullback (eraseBoundaryCoordinate i)
    (P (eraseBoundaryFace e i))

def orderedBoundaryPartition
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1)) :
    FacePartition (Fin (j + 1) → G) :=
  FacePartition.joinFinset
    (Finset.univ : Finset (Fin (j + 1)))
    (orderedImmediateBoundaryPartition P e)

theorem orderedBoundaryPartition_le_immediate
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1)) (i : Fin (j + 1)) :
    orderedBoundaryPartition P e ≤
      orderedImmediateBoundaryPartition P e i := by
  exact FacePartition.joinFinset_le_of_mem
    (orderedImmediateBoundaryPartition P e)
    (Finset.mem_univ i)

theorem orderedBoundaryPartition_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1)) :
    orderedBoundaryPartition fine e ≤
      orderedBoundaryPartition coarse e := by
  unfold orderedBoundaryPartition
  apply FacePartition.le_joinFinset_iff.mpr
  intro i _
  exact le_trans
    (orderedBoundaryPartition_le_immediate fine e i)
    (FacePartition.pullback_mono (eraseBoundaryCoordinate i)
      (hfc (eraseBoundaryFace e i)))

theorem mem_orderedBoundaryPartition_part_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (x y : Fin (j + 1) → G) :
    y ∈ (orderedBoundaryPartition P e).part x ↔
      ∀ i : Fin (j + 1),
        eraseBoundaryCoordinate i y ∈
          (P (eraseBoundaryFace e i)).part
            (eraseBoundaryCoordinate i x) := by
  rw [orderedBoundaryPartition,
    FacePartition.mem_part_joinFinset_iff]
  simp only [Finset.mem_univ, forall_const,
    orderedImmediateBoundaryPartition,
    FacePartition.mem_part_pullback_iff_image_mem]

theorem mem_orderedBoundaryPartition_part_iff_part_eq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (x y : Fin (j + 1) → G) :
    y ∈ (orderedBoundaryPartition P e).part x ↔
      ∀ i : Fin (j + 1),
        (P (eraseBoundaryFace e i)).part
            (eraseBoundaryCoordinate i y) =
          (P (eraseBoundaryFace e i)).part
            (eraseBoundaryCoordinate i x) := by
  rw [mem_orderedBoundaryPartition_part_iff]
  constructor
  · intro h i
    exact
      ((P (eraseBoundaryFace e i)).mem_part_iff_part_eq_part
        (Finset.mem_univ (eraseBoundaryCoordinate i y))
        (Finset.mem_univ (eraseBoundaryCoordinate i x))).1
        (h i)
  · intro h i
    exact
      ((P (eraseBoundaryFace e i)).mem_part_iff_part_eq_part
        (Finset.mem_univ (eraseBoundaryCoordinate i y))
        (Finset.mem_univ (eraseBoundaryCoordinate i x))).2
        (h i)

theorem orderedFaceTuple_mem_boundary_part_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (x y : Fin k → G) :
    orderedFaceTuple e y ∈
        (orderedBoundaryPartition P e).part
          (orderedFaceTuple e x) ↔
      ∀ i : Fin (j + 1),
        orderedFaceTuple (eraseBoundaryFace e i) y ∈
          (P (eraseBoundaryFace e i)).part
            (orderedFaceTuple (eraseBoundaryFace e i) x) := by
  rw [mem_orderedBoundaryPartition_part_iff]
  constructor
  · intro h i
    rw [orderedFaceTuple_eraseBoundaryFace e i y,
      orderedFaceTuple_eraseBoundaryFace e i x]
    exact h i
  · intro h i
    rw [← orderedFaceTuple_eraseBoundaryFace e i y,
      ← orderedFaceTuple_eraseBoundaryFace e i x]
    exact h i

theorem complexity_orderedBoundaryPartition_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1)) :
    FacePartition.complexity
        (orderedBoundaryPartition P e) ≤
      ∏ i : Fin (j + 1),
        FacePartition.complexity
          (P (eraseBoundaryFace e i)) := by
  calc
    FacePartition.complexity
        (orderedBoundaryPartition P e) ≤
        ∏ i : Fin (j + 1),
          FacePartition.complexity
            (orderedImmediateBoundaryPartition P e i) := by
      exact FacePartition.complexity_joinFinset_le
        (Finset.univ : Finset (Fin (j + 1)))
        (orderedImmediateBoundaryPartition P e)
    _ ≤
        ∏ i : Fin (j + 1),
          FacePartition.complexity
            (P (eraseBoundaryFace e i)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Nat.zero_le _
      intro i _
      exact FacePartition.complexity_pullback_le
        (eraseBoundaryCoordinate i) (P (eraseBoundaryFace e i))

theorem complexity_orderedBoundaryPartition_le_pow
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j M : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (hP : ∀ g, FacePartition.complexity (P g) ≤ M)
    (e : OrderedFace k (j + 1)) :
    FacePartition.complexity
        (orderedBoundaryPartition P e) ≤
      M ^ (j + 1) := by
  calc
    FacePartition.complexity
        (orderedBoundaryPartition P e) ≤
        ∏ i : Fin (j + 1),
          FacePartition.complexity
            (P (eraseBoundaryFace e i)) :=
      complexity_orderedBoundaryPartition_le P e
    _ ≤ ∏ _i : Fin (j + 1), M := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Nat.zero_le _
      intro i _
      exact hP (eraseBoundaryFace e i)
    _ = M ^ (j + 1) := by simp

noncomputable def orderedBoundaryAtomAt
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (x : Fin (j + 1) → G) :
    (orderedBoundaryPartition P e).parts :=
  ⟨(orderedBoundaryPartition P e).part x,
    (orderedBoundaryPartition P e).part_mem.2
      (Finset.mem_univ x)⟩

@[simp]
theorem orderedBoundaryAtomAt_val
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (x : Fin (j + 1) → G) :
    (orderedBoundaryAtomAt P e x).1 =
      (orderedBoundaryPartition P e).part x :=
  rfl

theorem mem_orderedBoundaryAtomAt_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (x y : Fin (j + 1) → G) :
    y ∈ (orderedBoundaryAtomAt P e x).1 ↔
      ∀ i : Fin (j + 1),
        eraseBoundaryCoordinate i y ∈
          (P (eraseBoundaryFace e i)).part
            (eraseBoundaryCoordinate i x) :=
  mem_orderedBoundaryPartition_part_iff P e x y

noncomputable def orderedBoundaryStructured
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (f : (Fin (j + 1) → G) → ℝ) :
    (Fin (j + 1) → G) → ℝ :=
  conditionalMean (orderedBoundaryPartition P e) f

noncomputable def orderedBoundaryEnergy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (f : (Fin (j + 1) → G) → ℝ) : ℝ :=
  partitionEnergy (orderedBoundaryPartition P e) f

theorem orderedBoundaryEnergy_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1))
    (f : (Fin (j + 1) → G) → ℝ) :
    orderedBoundaryEnergy coarse e f ≤
      orderedBoundaryEnergy fine e f :=
  partitionEnergy_mono
    (orderedBoundaryPartition fine e)
    (orderedBoundaryPartition coarse e)
    (orderedBoundaryPartition_mono hfc e) f

theorem orderedBoundaryEnergy_sub_eq_mean_sq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1))
    (f : (Fin (j + 1) → G) → ℝ) :
    orderedBoundaryEnergy fine e f -
        orderedBoundaryEnergy coarse e f =
      mean (fun x =>
        (orderedBoundaryStructured fine e f x -
          orderedBoundaryStructured coarse e f x) ^ 2) := by
  exact partitionEnergy_sub_eq_mean_sq
    (orderedBoundaryPartition fine e)
    (orderedBoundaryPartition coarse e)
    (orderedBoundaryPartition_mono hfc e) f

structure OrderedPartitionComplex
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ) where
  partition :
    (j : Fin (r + 1)) →
      (e : OrderedFace k j.1) →
        FacePartition (Fin j.1 → G)

namespace OrderedPartitionComplex

def layer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (j : ℕ) (hj : j ≤ r) :
    OrderedFacePartitionSystem G k j :=
  C.partition ⟨j, Nat.lt_succ_iff.mpr hj⟩

def boundary
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r j : ℕ}
    (C : OrderedPartitionComplex G k r)
    (hj : j < r)
    (e : OrderedFace k (j + 1)) :
    FacePartition (Fin (j + 1) → G) :=
  orderedBoundaryPartition (C.layer j (Nat.le_of_lt hj)) e

def Refines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r) : Prop :=
  ∀ j e, fine.partition j e ≤ coarse.partition j e

theorem Refines.refl
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r) :
    C.Refines C :=
  fun _ _ => le_rfl

theorem Refines.trans
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C D E : OrderedPartitionComplex G k r}
    (hCD : C.Refines D) (hDE : D.Refines E) :
    C.Refines E :=
  fun j e => le_trans (hCD j e) (hDE j e)

theorem boundary_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r j : ℕ}
    {fine coarse : OrderedPartitionComplex G k r}
    (hfc : fine.Refines coarse)
    (hj : j < r)
    (e : OrderedFace k (j + 1)) :
    fine.boundary hj e ≤ coarse.boundary hj e := by
  apply orderedBoundaryPartition_mono
  intro g
  exact hfc
    ⟨j, Nat.lt_succ_iff.mpr (Nat.le_of_lt hj)⟩ g

end OrderedPartitionComplex

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SubquadraticRankPayment
noncomputable section
namespace OAI

section

namespace Erdos3

theorem affine_recurrence_le {f : ℕ → ℝ} {q B : ℝ} (hq : 1 < q) (hB : 0 ≤ B)
    (hstep : ∀ n, f (n + 1) ≤ q * f n + B) (n : ℕ) :
    f n ≤ q ^ n * (f 0 + B / (q - 1)) := by
  have hq0 : 0 ≤ q := by linarith
  have hden : q - 1 ≠ 0 := by linarith
  have hoff : B + B / (q - 1) = q * (B / (q - 1)) := by
    field_simp
    ring
  have h : f n + B / (q - 1) ≤ q ^ n * (f 0 + B / (q - 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        f (n + 1) + B / (q - 1) ≤ q * f n + B + B / (q - 1) :=
          add_le_add (hstep n) le_rfl
        _ = q * (f n + B / (q - 1)) := by rw [add_assoc, hoff, mul_add]
        _ ≤ q * (q ^ n * (f 0 + B / (q - 1))) :=
          mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * (f 0 + B / (q - 1)) := by rw [pow_succ]; ring
  exact (le_add_of_nonneg_right (div_nonneg hB (by linarith))).trans h

theorem log_rank_step {R R' C q : ℝ} (hR : 1 ≤ R) (hR' : 0 < R')
    (hC : 0 < C) (hq : 0 ≤ q) (hstep : R' ≤ C * (1 + R) ^ q) :
    Real.log R' ≤ q * Real.log R + (Real.log C + q * Real.log 2) := by
  have hR0 : 0 < R := by linarith
  have hbase : 0 < 1 + R := by linarith
  have hlog := Real.log_le_log hR' hstep
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hbase q).ne', Real.log_rpow hbase] at hlog
  have hsum : Real.log (1 + R) ≤ Real.log 2 + Real.log R := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hR0.ne']
    apply Real.log_le_log hbase
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hq
  linarith

theorem log_rank_recurrence_le {R : ℕ → ℝ} {C q : ℝ}
    (hR : ∀ n, 1 ≤ R n) (hC : 1 ≤ C) (hq : 1 < q)
    (hstep : ∀ n, R (n + 1) ≤ C * (1 + R n) ^ q) (n : ℕ) :
    Real.log (R n) ≤ q ^ n *
      (Real.log (R 0) + (Real.log C + q * Real.log 2) / (q - 1)) := by
  apply affine_recurrence_le (f := fun n => Real.log (R n)) hq _ _ n
  · exact add_nonneg (Real.log_nonneg hC)
      (mul_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  · intro n
    exact log_rank_step (hR n) (by linarith [hR (n + 1)]) (by linarith)
      (by linarith) (hstep n)

theorem log_rank_at_selected_level {R : ℕ → ℝ} {C q K p : ℝ}
    (hR : ∀ n, 1 ≤ R n) (hC : 1 ≤ C) (hq : 1 < q)
    (hK : 1 < K) (hp : 1 ≤ p)
    (hstep : ∀ n, R (n + 1) ≤ C * (1 + R n) ^ q) :
    Real.log (R ⌊levelCoefficient K * Real.log p⌋₊) ≤
      p ^ (levelCoefficient K * Real.log q) *
        (Real.log (R 0) + (Real.log C + q * Real.log 2) / (q - 1)) := by
  apply (log_rank_recurrence_le hR hC hq hstep _).trans
  apply mul_le_mul_of_nonneg_right
    (pow_floor_log_le hq hp (levelCoefficient_pos hK).le)
  exact add_nonneg (Real.log_nonneg (hR 0))
    (div_nonneg (add_nonneg (Real.log_nonneg hC)
      (mul_nonneg (by linarith) (Real.log_nonneg (by norm_num)))) (by linarith))

theorem subquadratic_rank_exponents {K q : ℝ} (hK : 2 ≤ K)
    (hq : 1 ≤ q) (hq2 : q < 2) :
    let t := levelCoefficient K
    let ν := gainExponent K
    let μ := t * Real.log q
    let β := 1 - (ν - μ) / 2
    0 < t ∧ 0 < ν ∧ 0 ≤ μ ∧ μ < ν ∧ 1 / 4 < β ∧ β < 1 ∧ μ < β + ν - 1 := by
  dsimp only
  have ht := levelCoefficient_pos (show 1 < K by linarith)
  obtain ⟨hν, hνq⟩ := gainExponent_pos_le_quarter hK
  have hμ : 0 ≤ levelCoefficient K * Real.log q :=
    mul_nonneg ht.le (Real.log_nonneg hq)
  have hμν : levelCoefficient K * Real.log q < gainExponent K := by
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (by linarith : 0 < q) hq2) ht
  refine ⟨ht, hν, hμ, hμν, ?_, ?_, ?_⟩ <;> linarith

theorem density_invariant_with_general_loss {p p' L L' A C₀ loss β ν c : ℝ}
    (hp : 0 < p) (hp' : 0 ≤ p') (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hA : 0 ≤ A)
    (hinvariant : A * p ^ β + C₀ ≤ L)
    (hdrop : p' ≤ p - c * p ^ ν)
    (hlength : L - loss ≤ L')
    (hpayment : loss ≤ A * (β * c * p ^ (β + ν - 1))) :
    A * p' ^ β + C₀ ≤ L' := by
  have hpotential := mul_le_mul_of_nonneg_left
    (concave_power_drop hp hp' hβ0 hβ1 hdrop) hA
  linarith

end Erdos3

end

section

namespace Erdos3

theorem log_one_add_rank_recurrence {R : ℕ → ℝ} {C q : ℝ}
    (hR : ∀ n, 0 ≤ R n) (hC : 0 ≤ C) (hq : 1 < q)
    (hstep : ∀ n, R (n + 1) ≤ C * (1 + R n) ^ q) (n : ℕ) :
    Real.log (1 + R n) ≤ q ^ n * (Real.log (1 + R 0) + Real.log (C + 1) / (q - 1)) := by
  apply affine_recurrence_le (f := fun j => Real.log (1 + R j)) hq
    (Real.log_nonneg (by linarith)) _ n
  intro j
  have hbase : 0 < 1 + R j := by linarith [hR j]
  have hpow : 1 ≤ (1 + R j) ^ q := Real.one_le_rpow (by linarith [hR j]) (by linarith)
  have hbound : 1 + R (j + 1) ≤ (C + 1) * (1 + R j) ^ q := by
    nlinarith [hstep j]
  have hl := Real.log_le_log (by linarith [hR (j + 1)]) hbound
  rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hbase] at hl
  linarith

theorem log_one_add_rank_at_selected_level {R : ℕ → ℝ} {C q K p : ℝ}
    (hR : ∀ n, 0 ≤ R n) (hC : 0 ≤ C) (hq : 1 < q) (hK : 1 < K) (hp : 1 ≤ p)
    (hstep : ∀ n, R (n + 1) ≤ C * (1 + R n) ^ q) :
    Real.log (1 + R ⌊levelCoefficient K * Real.log p⌋₊) ≤
      p ^ (levelCoefficient K * Real.log q) *
        (Real.log (1 + R 0) + Real.log (C + 1) / (q - 1)) := by
  apply (log_one_add_rank_recurrence hR hC hq hstep _).trans
  apply mul_le_mul_of_nonneg_right (pow_floor_log_le hq hp (levelCoefficient_pos hK).le)
  exact add_nonneg (Real.log_nonneg (by linarith [hR 0]))
    (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))

end Erdos3

end

section

namespace Erdos3

open Filter

theorem eventually_rpow_log_le {μ δ A B : ℝ}
    (hgap : μ < δ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ p : ℝ in atTop, B * p ^ μ * Real.log (2 + p) ≤ A * p ^ δ := by
  have heps : 0 < A / (2 * B) := div_pos hA (by positivity)
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).bound heps
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with p hsmall hp
  have hp0 : 0 < p := by linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hpow0 : 0 ≤ p ^ (δ - μ) := Real.rpow_nonneg hp0.le _
  simp only [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hpow0] at hsmall
  have hlog : Real.log (2 + p) ≤ 2 * Real.log p := by
    rw [show 2 * Real.log p = Real.log (p * p) by rw [Real.log_mul hp0.ne' hp0.ne']; ring]
    apply Real.log_le_log (by linarith)
    nlinarith
  have hco : 0 ≤ B * p ^ μ := mul_nonneg hB.le (Real.rpow_nonneg hp0.le _)
  calc
    B * p ^ μ * Real.log (2 + p) ≤ B * p ^ μ * (2 * Real.log p) :=
      mul_le_mul_of_nonneg_left hlog hco
    _ = (2 * B * p ^ μ) * Real.log p := by ring
    _ ≤ (2 * B * p ^ μ) * (A / (2 * B) * p ^ (δ - μ)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = A * p ^ δ := by
      have hpow : p ^ μ * p ^ (δ - μ) = p ^ δ := by
        rw [← Real.rpow_add hp0]
        congr 1
        ring
      calc
        _ = A * (p ^ μ * p ^ (δ - μ)) := by field_simp
        _ = _ := by rw [hpow]

theorem eventually_subquadratic_rank_loss_paid {K q A c B : ℝ}
    (hK : 2 ≤ K) (hq : 1 ≤ q) (hq2 : q < 2)
    (hA : 0 < A) (hc : 0 < c) (hB : 0 < B) :
    let μ := levelCoefficient K * Real.log q
    let ν := gainExponent K
    let β := 1 - (ν - μ) / 2
    ∀ᶠ p : ℝ in atTop,
      B * p ^ μ * Real.log (2 + p) ≤ A * (β * c * p ^ (β + ν - 1)) := by
  dsimp only
  obtain ⟨_, _, _, _, hβ, _, hgap⟩ := subquadratic_rank_exponents hK hq hq2
  have hcoef : 0 < A * ((1 - (gainExponent K - levelCoefficient K * Real.log q) / 2) * c) :=
    mul_pos hA (mul_pos (by linarith) hc)
  simpa only [mul_assoc] using eventually_rpow_log_le hgap hcoef hB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativeAmplificationDiscount
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_relative_amplification_discount (s : ℕ) {H : ℝ} (hH : 1 < H) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧
      let κ := (1 - τ) ^ (s + 1)
      0 < κ ∧ κ < 1 ∧ 1 < κ * H ∧ 1 ≤ κ ^ 2 * H := by
  have hH0 : 0 < H := by linarith
  have hn : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.succ_pos s
  let τ := (H - 1) / (4 * (s + 1 : ℕ) * H)
  have ht : 0 < τ := div_pos (by linarith) (by positivity)
  have ht4 : τ ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (s + 1 : ℕ) * H)).mpr
    have hm := mul_le_mul_of_nonneg_right hn hH0.le
    nlinarith
  have ht1 : 0 < 1 - τ := by linarith
  let κ := (1 - τ) ^ (s + 1)
  have hk : 0 < κ := pow_pos ht1 _
  have hk1 : κ < 1 := pow_lt_one₀ ht1.le (by linarith) (by omega)
  have hbern := one_add_mul_le_pow (a := -τ) (by linarith : -2 ≤ -τ) (2 * (s + 1))
  have hpow : (1 + -τ) ^ (2 * (s + 1)) = κ ^ 2 := by
    rw [Nat.mul_comm, pow_mul]
    rfl
  rw [hpow] at hbern
  have heq : 4 * (s + 1 : ℕ) * H * τ = H - 1 := by
    dsimp only [τ]
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hbern hH0.le
  push_cast at hmul heq
  have hsq : 1 ≤ κ ^ 2 * H := by nlinarith
  have hkk : κ ^ 2 < κ := by nlinarith
  have hgain : 1 < κ * H := hsq.trans_lt (mul_lt_mul_of_pos_right hkk hH0)
  exact ⟨τ, ht, by linarith, hk, hk1, hgain, hsq⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AmplificationSourceResourceBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem amplificationResource_log_at_selected_level {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) :
    Real.log (amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ≤
      ((D : ℝ) + 2) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
  have hp1 : 1 ≤ p := by linarith
  have hK1 : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlog : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2p : Real.log 2 ≤ Real.log (2 + p) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hinner : (D : ℝ) * Real.log (2 + p) + 2 * Real.log 2 ≤
      ((D : ℝ) + 2) * Real.log (2 + p) := by nlinarith
  calc
    _ ≤ (K : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ *
        (D * Real.log (2 + p) + 2 * Real.log 2) :=
      log_amplificationResource_le hp hD hK _
    _ ≤ p ^ (1 / 4 : ℝ) * (D * Real.log (2 + p) + 2 * Real.log 2) :=
      mul_le_mul_of_nonneg_right (resource_base_at_selected_level hK1 hp1) (by positivity)
    _ ≤ p ^ (1 / 4 : ℝ) * (((D : ℝ) + 2) * Real.log (2 + p)) :=
      mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by linarith) _)
    _ = _ := by ring

theorem amplificationResource_log_add_two_at_selected_level {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) :
    Real.log (2 + amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ≤
      ((D : ℝ) + 3) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
  let j := ⌊levelCoefficient (K : ℝ) * Real.log p⌋₊
  have hr := amplificationResource_ge_two hp hD (by omega : 1 ≤ K) j
  have hlog : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
  have hq : 1 ≤ p ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hc : Real.log 2 ≤ p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
    (Real.log_le_log (by norm_num) (by linarith : 2 ≤ 2 + p)).trans
      (le_mul_of_one_le_left hlog hq)
  have hlift : Real.log (2 + amplificationResource p D K j) ≤
      Real.log (amplificationResource p D K j) + Real.log 2 := by
    calc
      _ ≤ Real.log (amplificationResource p D K j * 2) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = _ := Real.log_mul (by linarith) (by norm_num)
  calc
    _ ≤ Real.log (amplificationResource p D K j) + Real.log 2 := hlift
    _ ≤ ((D : ℝ) + 2) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) +
        p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
      add_le_add (amplificationResource_log_at_selected_level hp hD hK) hc
    _ = _ := by ring

noncomputable def amplificationSourceLogCoefficient (D E : ℕ) : ℝ :=
  (E : ℝ) * ((D : ℝ) + 3)

theorem amplificationSourceLogCoefficient_pos (D : ℕ) {E : ℕ} (hE : 1 ≤ E) :
    0 < amplificationSourceLogCoefficient D E := by
  unfold amplificationSourceLogCoefficient
  have hE0 : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  positivity

theorem amplificationSource_final_cost_log_bound {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (E : ℕ) :
    Real.log ((2 + amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ^ E) ≤
      amplificationSourceLogCoefficient D E * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
  rw [Real.log_pow]
  calc
    _ ≤ (E : ℝ) * (((D : ℝ) + 3) * p ^ (1 / 4 : ℝ) * Real.log (2 + p)) :=
      mul_le_mul_of_nonneg_left (amplificationResource_log_add_two_at_selected_level hp hD hK)
        (Nat.cast_nonneg E)
    _ = _ := by unfold amplificationSourceLogCoefficient; ring

theorem amplificationSource_final_cost_spec {p : ℝ} {D K E : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (hE : 1 ≤ E) :
    let j := ⌊levelCoefficient (K : ℝ) * Real.log p⌋₊
    let Pj := amplificationResource p D K j
    let U := (2 + Pj) ^ E
    1 ≤ U ∧ Pj ≤ U ∧ 0 < U ∧
      Real.log U ≤ amplificationSourceLogCoefficient D E *
        p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
  dsimp only
  refine ⟨amplificationFinalCost_one_le hp hD (by omega) E _,
    amplificationFinalCost_resource_le hp hD (by omega) hE _,
    amplificationFinalCost_pos hp hD (by omega) E _,
    amplificationSource_final_cost_log_bound hp hD hK E⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AmplificationSourceRankBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def amplificationSourceRankLogConstant (b C : ℕ) (K : ℝ) : ℝ :=
  1 + levelCoefficient K * Real.log b + C

theorem amplificationSourceRankLogConstant_pos {b C : ℕ} {K : ℝ}
    (hb : 1 ≤ b) (hK : 1 < K) :
    0 < amplificationSourceRankLogConstant b C K := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hprod := mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg hb')
  unfold amplificationSourceRankLogConstant
  have := Nat.cast_nonneg (α := ℝ) C
  linarith

theorem log_linear_amplification_rank_le {b C d : ℕ} {K p : ℝ}
    (hb : 1 ≤ b) (hK : 1 < K) (hp : 2 ≤ p)
    (hd : d ≤ b ^ ⌊levelCoefficient K * Real.log p⌋₊ * ⌊(2 + p) ^ C⌋₊) :
    Real.log ((d : ℝ) + 1) ≤
      amplificationSourceRankLogConstant b C K * Real.log (2 + p) := by
  let j := ⌊levelCoefficient K * Real.log p⌋₊
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hbase : 1 ≤ (2 : ℝ) + p := by linarith
  have hbase0 : 0 < (2 : ℝ) + p := by linarith
  have hj : (j : ℝ) ≤ levelCoefficient K * Real.log p :=
    Nat.floor_le (mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg (by linarith)))
  have hfloor := Nat.floor_le (pow_nonneg hbase0.le C)
  have hd' : (d : ℝ) ≤ (b : ℝ) ^ j * (2 + p) ^ C := by
    have hcast : (d : ℝ) ≤ (b : ℝ) ^ j * (⌊(2 + p) ^ C⌋₊ : ℝ) := by
      exact_mod_cast hd
    exact hcast.trans (mul_le_mul_of_nonneg_left hfloor (pow_nonneg hb0.le _))
  have hone : 1 ≤ (b : ℝ) ^ j * (2 + p) ^ C :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb') (one_le_pow₀ hbase)
  have hlog := Real.log_le_log (by positivity : 0 < (d : ℝ) + 1)
    (show (d : ℝ) + 1 ≤ 2 * ((b : ℝ) ^ j * (2 + p) ^ C) by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hjlog : (j : ℝ) * Real.log b ≤
      (levelCoefficient K * Real.log b) * Real.log (2 + p) := by
    calc
      (j : ℝ) * Real.log b ≤ (levelCoefficient K * Real.log p) * Real.log b :=
        mul_le_mul_of_nonneg_right hj (Real.log_nonneg hb')
      _ = (levelCoefficient K * Real.log b) * Real.log p := by ring
      _ ≤ (levelCoefficient K * Real.log b) * Real.log (2 + p) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith : 0 < p) (by linarith))
          (mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg hb'))
  have htwo : Real.log 2 ≤ Real.log (2 + p) :=
    Real.log_le_log (by norm_num) (by linarith)
  unfold amplificationSourceRankLogConstant
  nlinarith

theorem log_linear_amplification_rank_source {b C d : ℕ} {K p : ℝ}
    (hb : 1 ≤ b) (hK : 1 < K) (hp : 2 ≤ p)
    (hd : d ≤ b ^ ⌊levelCoefficient K * Real.log p⌋₊ * ⌊(2 + p) ^ C⌋₊) :
    Real.log ((d : ℝ) + 1) ≤ amplificationSourceRankLogConstant b C K *
      p ^ (levelCoefficient K * Real.log 1) * Real.log (2 + p) := by
  simpa only [Real.log_one, mul_zero, Real.rpow_zero, mul_one] using
    log_linear_amplification_rank_le hb hK hp hd

end Erdos3

end

end OAI
end

