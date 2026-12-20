import ReciprocalSums.SimultaneousPrimes.CrossSector
import ReciprocalSums.Quantitative.Normalization

/-! The comparison gate at pairwise distinct directions.  The two coordinate
rows impose the same class and open real window in both directions. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle

open ReciprocalSums.Transference ReciprocalSums.Count
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)} {D : Frame κ} {x y : ℤ}
variable {X Z B H M A : ℕ}

def rowInterval (M : ℕ) (a : ℤ) (b c : ℝ) (w n : ℕ) : Prop :=
  (M:ℤ) ∣ (w:ℤ)*n-a ∧ b < (w:ℝ)*n ∧ (w:ℝ)*n < c

theorem rowInterval_between {a : ℤ} {b c : ℝ} {w i j k : ℕ}
    (h : i ≤ j) (h' : j ≤ k)
    (hl : rowInterval M a b c w i) (hr : rowInterval M a b c w k)
    (hc : j ≡ i [MOD M] ∨ j ≡ k [MOD M]) :
    rowInterval M a b c w j := by
  have hl' : (w:ℝ)*i ≤ (w:ℝ)*j := by exact_mod_cast Nat.mul_le_mul_left w h
  have hr' : (w:ℝ)*j ≤ (w:ℝ)*k := by exact_mod_cast Nat.mul_le_mul_left w h'
  refine ⟨?_,hl.2.1.trans_le hl',lt_of_le_of_lt hr' hr.2.2⟩
  have go (u : ℕ) (hu : rowInterval M a b c w u) (he : j ≡ u [MOD M]) :
      (M:ℤ) ∣ (w:ℤ)*j-a := by
    have hv : (M:ℤ) ∣ (w:ℤ) * ((j:ℤ)-u) := dvd_mul_of_dvd_right
      (Nat.modEq_iff_dvd.mp he.symm) _
    rw [show (w:ℤ)*j-a = (w:ℤ)*((j:ℤ)-u)+((w:ℤ)*u-a) by ring]
    exact dvd_add hv hu.1
  exact hc.elim (go i hl) (go k hr)

def rowCoordinates (D : Frame κ) (B : ℕ) (i : Fin κ) (n : ℕ) : Prop :=
  (D.forms.left i=1 → D.forms.right i=0 →
    rowInterval D.modulus D.r₀ ((D.u₀:ℝ)*B) ((D.u₁:ℝ)*B) (G D (some i)) n) ∧
  (D.forms.left i=0 → D.forms.right i=1 →
    rowInterval D.modulus D.s₀ ((D.v₀:ℝ)*B) ((D.v₁:ℝ)*B) (G D (some i)) n)

theorem rowCoordinates_between (D : Frame κ) (B : ℕ) :
    RowIntervals D.modulus (rowCoordinates D B) := by
  intro i x y z h h' hl hr hc
  exact ⟨fun a b => rowInterval_between h h' (hl.1 a b) (hr.1 a b) hc,
    fun a b => rowInterval_between h h' (hl.2 a b) (hr.2 a b) hc⟩

theorem rowCoordinates_true (hx : InClass D x y) (hw : openSite D B x y)
    {i : Fin κ} {n : ℕ} (hv : V D.forms x y (some i)=(G D (some i):ℤ)*n) :
    rowCoordinates D B i n := by
  constructor
  · intro a b
    have he : x = (G D (some i):ℤ)*n := by simpa [V,a,b] using hv
    have hr : (x:ℝ) = (G D (some i):ℝ)*n := by exact_mod_cast he
    exact ⟨by rw [← he]; exact hx.1, by rw [← hr]; exact hw.1⟩
  · intro a b
    have he : y = (G D (some i):ℤ)*n := by simpa [V,a,b] using hv
    have hr : (y:ℝ) = (G D (some i):ℝ)*n := by exact_mod_cast he
    exact ⟨by rw [← he]; exact hx.2, by rw [← hr]; exact hw.2⟩

namespace NormPlane
variable (N : NormPlane D.forms e)

def coordinateGate (D : Frame κ) (N : NormPlane D.forms e) (B A X : ℕ) :=
  rowGate (N.rowFactors D) (rowCoordinates D B) (2*A*X)

theorem from_coordinateGate (hc : Coordinates D.forms) (α : 𝓞 E)
    (ha : ∀ i, N.coordinateGate D B A X i (rowEntries e N.rows α i)) :
    ∃ x y : ℤ, α = N.point x y ∧ InClass D x y ∧ openSite D B x y := by
  obtain ⟨i,j,h₀,h₁,h₂,h₃⟩ := hc
  obtain ⟨r,-,-,hr,hr'⟩ := ha i
  obtain ⟨s,-,-,hs,hs'⟩ := ha j
  have ea : N.rows i = N.left := by simp [rows,h₀,h₁]
  have eb : N.rows j = N.right := by simp [rows,h₂,h₃]
  rw [rowEntries,ea,rowFactors,Nat.cast_mul,Nat.cast_mul,mul_assoc] at hr
  rw [rowEntries,eb,rowFactors,Nat.cast_mul,Nat.cast_mul,mul_assoc] at hs
  have vr := hr'.1 h₀ h₁
  have vs := hs'.2 h₂ h₃
  refine ⟨(G D (some i):ℤ)*r,(G D (some j):ℤ)*s,N.realize hr hs,⟨vr.1,vs.1⟩,?_⟩
  simp only [openSite,Int.cast_mul,Int.cast_natCast]
  exact ⟨vr.2,vs.2⟩

theorem coordinateGate_of_point (h : Admissible D) (hc : InClass D x y) (hw : openSite D B x y)
    (hl : ∀ i, (G D (some i):ℤ) * Z < V D.forms x y (some i))
    (hr : ∀ i, height (N.rows i) ≤ A) (hs : height (coord e (N.point x y)) ≤ X)
    (i : Fin κ) : N.coordinateGate D B A X i (rowEntries e N.rows (N.point x y) i) := by
  obtain ⟨n,hn,hv,he⟩ := N.row_quotient h hc hl i
  refine ⟨n,by omega,?_,he,rowCoordinates_true hc hw hv⟩
  have hh : (rowEntries e N.rows (N.point x y) i).natAbs ≤ 2*A*X :=
    (dot_size _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hr i)) hs)
  rwa [he,Int.natAbs_natCast] at hh

theorem site_bounds (h : Admissible D) :
    ∃ H : ℕ, 0 < H ∧ ∀ B : ℕ, 0 < B → ∀ x y : ℤ, openSite D B x y →
      ((x ∈ Icc 0 (↑(H*B):ℤ)) ∧ (y ∈ Icc 0 (↑(H*B):ℤ))) ∧
      height (coord e (N.point x y)) ≤ H*B := by
  obtain ⟨w,hw⟩ := exists_nat_gt (max (D.u₁:ℝ) (D.v₁:ℝ))
  let H := w*(height (coord e N.u)+height (coord e N.v))+w+1
  refine ⟨H,by unfold H; omega,?_⟩
  intro B hB x y hz
  have step (r : ℤ) (a b : ℚ) (ha : 0 < a) (hb : (b:ℝ) < w)
      (hs : (a:ℝ)*B < r ∧ (r:ℝ) < (b:ℝ)*B) : 0 ≤ r ∧ r.natAbs ≤ w*B := by
    have hp : (0:ℝ) < a := by exact_mod_cast ha
    have hl : (0:ℝ)<r := lt_trans (by positivity) hs.1
    have ht := hs.2.trans (mul_lt_mul_of_pos_right hb (by exact_mod_cast hB : (0:ℝ)<B))
    have hl' : (0:ℤ)<r := by exact_mod_cast hl
    have ht' : r < (↑(w*B):ℤ) := by exact_mod_cast ht
    omega
  obtain ⟨hx,hx'⟩ := step x _ _ h.area.1 ((le_max_left _ _).trans_lt hw) hz.1
  obtain ⟨hy,hy'⟩ := step y _ _ h.area.2.2.1 ((le_max_right _ _).trans_lt hw) hz.2
  have hb' : w*B ≤ H*B := Nat.mul_le_mul_right _ (by unfold H; omega)
  refine ⟨⟨mem_Icc.mpr ⟨hx,by omega⟩,mem_Icc.mpr ⟨hy,by omega⟩⟩,?_⟩
  rw [point,coord_add,coord_smul,coord_smul]
  have hab (u v : ℤ) (hu : u.natAbs ≤ height (coord e N.u))
      (hv : v.natAbs ≤ height (coord e N.v)) :
      (x*u+y*v).natAbs ≤ H*B := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    refine (Nat.add_le_add (Nat.mul_le_mul hx' hu) (Nat.mul_le_mul hy' hv)).trans ?_
    unfold H
    ring_nf
    omega
  exact max_le (hab _ _ (le_max_left _ _) (le_max_left _ _))
    (hab _ _ (le_max_right _ _) (le_max_right _ _))

def latticeSites (D : Frame κ) (N : NormPlane D.forms e) (B X : ℕ) : Finset (𝓞 E) :=
  (((Icc (0:ℤ) (X:ℤ) ×ˢ Icc (0:ℤ) (X:ℤ)).filter
    fun z => InClass D z.1 z.2 ∧ openSite D B z.1 z.2).image fun z => N.point z.1 z.2)

theorem latticeSite_origin (α : 𝓞 E) (ha : α ∈ N.latticeSites D B X) :
    ∃ x y : ℤ, α=N.point x y ∧ InClass D x y ∧ openSite D B x y := by
  obtain ⟨⟨x,y⟩,hz,rfl⟩ := mem_image.mp ha
  exact ⟨x,y,rfl,(mem_filter.mp hz).2⟩

theorem scaled_site (h : Admissible D) (H C : ℕ) :
    ∀ᶠ Z : ℕ in atTop, ∀ B : ℕ, 0 < B → H*B=Z^(scaleExponent κ) →
      ∀ x y : ℤ, openSite D B x y →
      (∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i)) ∧
      C*Z^(scaleExponent κ) ≤ Ideal.absNorm (gen (N.point x y)) := by
  obtain ⟨c,hc,hfloor⟩ := h.real_floor
  let L := max (univ.sup (G D)) (C*H)
  obtain ⟨Z₀,h₀⟩ := exists_nat_gt ((L:ℝ)*(H:ℝ)/c)
  filter_upwards [eventually_ge_atTop Z₀,eventually_ge_atTop 1] with Z hz hz'
  intro B hB he x y hw
  have h₁ : (0:ℝ)<B := by exact_mod_cast hB
  have hZ : (0:ℝ)<Z := by exact_mod_cast Nat.lt_of_succ_le hz'
  have h₂ : (Z:ℝ)^2 ≤ (H:ℝ)*B := by
    exact_mod_cast (show Z^2 ≤ H*B by
      rw [he];exact Nat.pow_le_pow_right hz' (by have := (scaleExponent_ge κ); omega))
  have hH : 0 < H := Nat.pos_of_ne_zero fun h0 => by
    rw [h0,zero_mul] at he
    exact (pow_ne_zero (scaleExponent κ) (by omega : Z ≠ 0)) he.symm
  have h₃ : (0:ℝ)<H := by exact_mod_cast hH
  have hsmall : (L:ℝ)*Z < (B:ℝ)*c := by
    have hh := (div_lt_iff₀ hc).mp (h₀.trans_le (by exact_mod_cast hz : (Z₀:ℝ)≤Z))
    apply (mul_lt_mul_iff_left₀ h₃).mp
    calc
      (L:ℝ)*Z*H = (L:ℝ)*H*Z := by ring
      _ < (Z:ℝ)*c*Z := mul_lt_mul_of_pos_right hh hZ
      _ = (Z:ℝ)^2*c := by ring
      _ ≤ (H:ℝ)*B*c := mul_le_mul_of_nonneg_right h₂ hc.le
      _ = (B:ℝ)*c*H := by ring
  have hv := hfloor ((x:ℝ)/B) ((y:ℝ)/B)
    ((le_div_iff₀ h₁).mpr hw.1.1.le) ((div_le_iff₀ h₁).mpr hw.1.2.le)
    ((le_div_iff₀ h₁).mpr hw.2.1.le) ((div_le_iff₀ h₁).mpr hw.2.2.le)
  constructor
  · intro i
    have hli : G D (some i) ≤ L :=
      (Finset.le_sup (f:=G D) (mem_univ (some i))).trans (le_max_left _ _)
    have ht : (G D (some i):ℝ)*Z < ((V D.forms x y (some i):ℤ):ℝ) := by
      rw [← rescale_lines D.forms x y h₁.ne' i]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hli) hZ.le).trans_lt
        (hsmall.trans_le (mul_le_mul_of_nonneg_left (hv _) h₁.le))
    exact_mod_cast ht
  · have hle : C*H ≤ L*Z :=
      (le_max_right _ _).trans (Nat.le_mul_of_pos_right L hz')
    have ht : ((C*(H*B):ℕ):ℝ) ≤ ((V D.forms x y none:ℤ):ℝ) := by
      rw [← mul_assoc,Nat.cast_mul,← rescale_quad D.forms x y h₁.ne']
      calc
        _ ≤ ((L:ℝ)*Z)*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) h₁.le
        _ ≤ (B:ℝ)*c*B := mul_le_mul_of_nonneg_right hsmall.le h₁.le
        _ = (B:ℝ)^2*c := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hv _) (sq_nonneg _)
    have hzq : ((C*(H*B):ℕ):ℤ) ≤ V D.forms x y none := by exact_mod_cast ht
    rw [N.ideal_norm,← he]
    exact (show C*(H*B) ≤ (V D.forms x y none).natAbs by omega).trans
      (Nat.le_mul_of_pos_left _ N.pos)

end NormPlane
end ReciprocalSums.CrossKai
