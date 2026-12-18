import DotsFrobAvoid

/-! Red72. Frobenius satisfies its quadratic on the actual split
Legendre point group over EVERY characteristic-p extension field.
The trace is the integer from counting E(F_p), not a characteristic
polynomial hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
noncomputable section
namespace DotsCurve.FrobProof
open Inert WeierstrassCurve AstraSelmer TateImage
open scoped Classical

section Hom
variable {A : Type} [AddCommGroup A] [Infinite A]

private lemma constant_off {S : Set A} (h : S.Finite) (L : A →+ A) (a : A)
    (hh : ∀ x, x ∉ S → L x = a) (x : A) : L x = 0 := by
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
    (h.union (h.image (fun z => z-x))).toFinset
  rw [Set.Finite.mem_toFinset,Set.mem_union,not_or] at ht
  have hx : x+t ∉ S := fun H => ht.2 ⟨x+t,H,by abel⟩
  have e := hh (x+t) hx
  rw [map_add,hh t ht.1,add_eq_right] at e
  exact e
end Hom

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {u : ZMod p}

theorem geometric [IsAlgClosed k] (hp : 2<p) (hd : (E (subfield k u)).Δ ≠ 0)
    (R : Fiber k u) :
    frob k u (frob k u R) + p • R = ((p:ℤ)+1-Nat.card (Points u)) • frob k u R := by
  obtain ⟨h₁,h₂,hc⟩ := signs_total hd
  letI : Fintype (fixed (frob k u)) := Fintype.ofFinite _
  letI : Fintype (fixed (-frob k u)) := Fintype.ofFinite _
  let : Infinite (Fiber k u) := many hd
  have hv : subfield k u ≠ 0 := by
    intro e
    rw [discriminant,e] at hd
    exact hd (by ring)
  have hS := bad_pullback _ frob_inj (bad_finite hv)
  let F := frob k u
  let op : Fiber k u →+ Fiber k u := F.comp F - F + p • (AddMonoidHom.id _ - F) +
    Nat.card (fixed F) • F
  have hh : op R = 0 := by
    refine constant_off hS op (-tail F) ?_ R
    intro X hX
    have h : Admissible F (F (F X) - F X) := by
      by_contra e
      exact hX e
    have ht : F (X-F X) = -(F (F X) - F X) := by rw [map_sub,neg_sub]
    exact weighted_sum hp h ht rfl hc
  change F (F R) - F R + p • (R-F R) + Nat.card (fixed F) • F R = 0 at hh
  change F (F R) + p • R = ((p:ℤ)+1-Nat.card (Points u)) • F R
  have hc' : Nat.card (fixed F) = Nat.card (Points u) := fixed_points k u
  rw [hc',smul_sub] at hh
  rw [sub_smul,add_smul,one_smul,natCast_zsmul,natCast_zsmul]
  rw [←sub_eq_zero]
  convert hh using 1
  abel

theorem equation_all (hp : 2<p) (hd : (E (subfield k u)).Δ ≠ 0)
    (R : Fiber k u) :
    frob k u (frob k u R) + p • R = ((p:ℤ)+1-Nat.card (Points u)) • frob k u R := by
  let L := AlgebraicClosure k
  let i : k →+* L := algebraMap k L
  have he : i (subfield k u) = subfield L u := by
    rw [←ZMod.natCast_zmod_val u]
    simp only [map_natCast]
  have hd' : (E (subfield L u)).Δ ≠ 0 := by
    have H := (map_ne_zero_iff i i.injective).mpr hd
    rw [discriminant,map_mul,map_mul,map_pow,map_ofNat,map_pow,map_sub,map_one,he] at H
    rwa [discriminant]
  let B := pointHom i he
  have hB (P : Fiber k u) : B (frob k u P) = frob L u (B P) := by
    cases P with
    | zero => rfl
    | some x y h => exact (Affine.Point.some.injEq ..).mpr ⟨map_pow i x p,map_pow i y p⟩
  apply (show Function.Injective B from onPoints_injective i he)
  rw [map_add,map_nsmul,map_zsmul,hB,hB]
  exact geometric hp hd' (B R)

theorem counted (m : ℚ) (hp : 2<p) (hd : (E (subfield k (muBar m p))).Δ ≠ 0)
    (R : Fiber k (muBar m p)) :
    frob k (muBar m p) (frob k (muBar m p) R) + p • R =
      pointTrace m p • frob k (muBar m p) R :=
  equation_all hp hd R

end DotsCurve.FrobProof
#print axioms DotsCurve.FrobProof.geometric
#print axioms DotsCurve.FrobProof.equation_all
#print axioms DotsCurve.FrobProof.counted