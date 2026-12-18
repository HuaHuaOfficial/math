import RootSignedBox

/-! Arbitrary local residue conditions in the centered integer box. -/
noncomputable section
open scoped BigOperators Classical Function
namespace G5.RootSignedCRT
open G5.RootSignedBox G5.AstraCRT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem plane_red_int (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q))
    (z : ℤ×ℤ) (i : ι) :
    plane q hq (red (∏ i,q i) z) i = red (q i) z := by
  change (ZMod.prodEquivPi q hq (z.1:ZMod (∏ i,q i)) i,
    ZMod.prodEquivPi q hq (z.2:ZMod (∏ i,q i)) i) = _
  rw [map_intCast,map_intCast]
  rfl

theorem membership_int (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q))
    (S : ∀ i, Finset (ZMod (q i) × ZMod (q i))) (z : ℤ×ℤ) :
    red (∏ i,q i) z ∈ residues q hq S ↔ ∀ i, red (q i) z ∈ S i := by
  rw [residues,Finset.mem_map]
  constructor
  · rintro ⟨w,hw,he⟩ i
    have e := (plane q hq).eq_symm_apply.mp he.symm
    rw [← plane_red_int q hq,e]
    exact Fintype.mem_piFinset.mp hw i
  · intro h
    refine ⟨plane q hq (red (∏ i,q i) z),Fintype.mem_piFinset.mpr ?_,
      (plane q hq).symm_apply_apply _⟩
    intro i
    rw [plane_red_int]
    exact h i

theorem count_error (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q))
    (hpos : ∀ i, 0<q i) (Y : ℕ) (S : ∀ i, Finset (ZMod (q i) × ZMod (q i))) :
    |(((square Y).filter (fun z ↦ ∀ i, red (q i) z ∈ S i)).card:ℝ) -
      (2*(Y:ℝ))^2*(∏ i,((S i).card:ℝ)/(q i:ℝ)^2)| ≤
      4*((Y:ℝ)*(∏ i,q i)+((∏ i,q i):ℝ)^2) := by
  let d := ∏ i,q i
  have hd : 0<d := Finset.prod_pos (fun i _ ↦ hpos i)
  let : NeZero d := ⟨hd.ne'⟩
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  let R := residues q hq S
  have he := box_error (d:=d) Y R
  have hf : (square Y).filter (fun z ↦ ∀ i,red (q i) z∈S i) =
      (square Y).filter (fun z ↦ red d z∈R) := by
    apply Finset.filter_congr
    intro z _
    exact (membership_int q hq S z).symm
  have hmain : (R.card:ℝ)*(2*(Y:ℝ)/d)^2 =
      (2*(Y:ℝ))^2*(∏ i,((S i).card:ℝ)/(q i:ℝ)^2) := by
    have hc : (R.card:ℝ)=∏ i,((S i).card:ℝ) := by
      simp only [R,card_residues,Nat.cast_prod]
    rw [hc,Finset.prod_div_distrib,Finset.prod_pow]
    have heq : (d:ℝ)=∏ i,(q i:ℝ) := by simp only [d,Nat.cast_prod]
    rw [← heq]
    rw [div_pow]
    ring
  have hcard : (R.card:ℝ)≤(d:ℝ)^2 := by
    have h := Finset.card_le_univ R
    have h' : R.card≤d^2 := by simpa only [Fintype.card_prod,ZMod.card,pow_two] using h
    exact_mod_cast h'
  have hr : (R.card:ℝ)*(4*(Y:ℝ)/d+1)≤4*((Y:ℝ)*d+(d:ℝ)^2) := by
    calc
      _ ≤ (d:ℝ)^2*(4*(Y:ℝ)/d+1) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4*(Y:ℝ)*d+(d:ℝ)^2 := by
        have algebra (x z : ℝ) (hz : z≠0) : z^2*(4*x/z+1)=4*x*z+z^2 := by
          field_simp
        exact algebra Y d hd'.ne'
      _ ≤ _ := by nlinarith [sq_nonneg (d:ℝ)]
  rw [hf,← hmain]
  simpa only [d,Nat.cast_prod] using he.trans hr

end G5.RootSignedCRT
#print axioms G5.RootSignedCRT.membership_int
#print axioms G5.RootSignedCRT.count_error
