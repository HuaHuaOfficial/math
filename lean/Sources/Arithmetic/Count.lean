import AstraCollision
import RootSieveAssembly

/-! A concrete weighted sum for the simultaneous prime problem.
The variables run over an actual bounded set of lattice points. There is no
primitivity, distinctness, or outside-the-modulus filter in the weights. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace G5.AstraCount
open DotsRaw DotsRectangle DotsTerminal G5.AstraCollision G5.RootSieveAssembly
variable {K N L A B C a b x y X U V W : ℕ} {t η : ℚ} {H : ℝ}

def box (L a b : ℕ) (t η : ℚ) (H : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (⌊((t:ℝ)+η)*H⌋₊+1)).product
    (Finset.range (⌊(1+(η:ℝ))*H⌋₊+1))).filter fun z =>
      z.1 ≡ a [MOD L] ∧ z.2 ≡ b [MOD L] ∧ Inside t η ((z.1:ℝ)/H) ((z.2:ℝ)/H)

theorem mem_box (hh : 0<H) :
    (x,y)∈box L a b t η H ↔
    x ≡ a [MOD L] ∧ y ≡ b [MOD L] ∧ Inside t η ((x:ℝ)/H) ((y:ℝ)/H) := by
  refine ⟨fun e => (Finset.mem_filter.mp e).2,fun e => Finset.mem_filter.mpr ⟨?_, e⟩⟩
  obtain ⟨hx, hy⟩ := e.2.2
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    exact (div_le_iff₀ hh).mp (by linarith [(abs_le.mp hx).2])
  · apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    exact (div_le_iff₀ hh).mp (by linarith [(abs_le.mp hy).2])

def theta (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def normPrime (n : ℕ) : ℝ := if n.Prime then 1 else 0

def wt (K A B C : ℕ) (z : ℕ × ℕ) : ℝ :=
  theta (z.1/A) * theta z.2 * theta ((z.1:ℤ)-z.2).toNat *
  theta (((K:ℤ)*z.2-z.1).toNat / B) * normPrime ((F K z.1 z.2).toNat / C)

def mass (K L A B C a b : ℕ) (t η : ℚ) (H : ℝ) : ℝ :=
  ∑ z ∈ box L a b t η H, wt K A B C z

theorem theta_nonneg (n : ℕ) : 0≤theta n := by
  unfold theta
  split
  · rename_i hp
    exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_rfl

theorem theta_pos (n : ℕ) : 0<theta n ↔ n.Prime := by
  unfold theta
  split
  · rename_i hp
    exact iff_of_true (Real.log_pos (by exact_mod_cast hp.one_lt)) hp
  · rename_i hp
    exact iff_of_false (lt_irrefl _) hp

theorem wt_nonneg (K A B C : ℕ) (z : ℕ × ℕ) : 0≤wt K A B C z := by
  unfold wt
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (theta_nonneg _)
    (theta_nonneg _)) (theta_nonneg _)) (theta_nonneg _))
    (by unfold normPrime; split <;> norm_num)

theorem wt_pos :
    0 < wt K A B C (x,y) ↔
    (((x/A).Prime ∧ y.Prime) ∧ ((x:ℤ)-y).toNat.Prime) ∧
    (((K:ℤ)*y-x).toNat / B).Prime ∧ ((F K x y).toNat / C).Prime := by
  have f (u : ℕ) : 0 < normPrime u ↔ u.Prime := by
    by_cases he : u.Prime <;> simp [normPrime,he]
  have g {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
      0<u*v ↔ 0<u ∧ 0<v := by
    rw [mul_pos_iff]
    exact or_iff_left (fun e => (not_lt.mpr hu) e.1)
  have h (n : ℕ) : 0 ≤ normPrime n := by unfold normPrime;split <;> norm_num
  unfold wt
  dsimp only
  rw [g (mul_nonneg (mul_nonneg (mul_nonneg (theta_nonneg _) (theta_nonneg _))
    (theta_nonneg _)) (theta_nonneg _)) (h _),
    g (mul_nonneg (mul_nonneg (theta_nonneg _) (theta_nonneg _)) (theta_nonneg _)) (theta_nonneg _),
    g (mul_nonneg (theta_nonneg _) (theta_nonneg _)) (theta_nonneg _),
    g (theta_nonneg _) (theta_nonneg _),theta_pos,theta_pos,theta_pos,theta_pos,f]
  tauto

theorem content_quotient {z : ℤ} (h : Content N C z) (hp : (z.toNat/C).Prime) :
    z=(C:ℤ)*((z.toNat/C:ℕ):ℤ) := by
  have hz : 0≤z := by
    by_contra! hs
    have he : z.toNat=0 := by omega
    rw [he,Nat.zero_div] at hp
    exact Nat.not_prime_zero hp
  have hd : C∣z.toNat := by
    rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg hz]
    obtain ⟨w,hw,-⟩ := h
    exact ⟨w,hw⟩
  rw [← Nat.cast_mul,Nat.mul_div_cancel' hd,Int.toNat_of_nonneg hz]

theorem weight_to_raw (h : RawLocal K N L A B C a b)
    (hx : x ≡ a [MOD L]) (hy : y ≡ b [MOD L]) (hp : 0 < wt K A B C (x,y)) :
    RawPrime K N L A B C a b x y (x/A) ((x:ℤ)-y).toNat
      (((K:ℤ)*y-x).toNat / B) ((F K x y).toNat / C) := by
  obtain ⟨⟨⟨hXp,hYp⟩,hUp⟩,hVp,hWp⟩ := wt_pos.mp hp
  obtain ⟨hX,-,hU,hV,hW⟩ := h.data x y hx hy
  refine upgrade h ⟨hx,hy,hXp,hYp,hUp,hVp,hWp,?_,?_,content_quotient hV hVp,
    content_quotient hW hWp⟩
  · obtain ⟨q,hq,-⟩ := hX
    have hxd : A∣x := Int.natCast_dvd_natCast.mp ⟨q,hq⟩
    exact (Nat.mul_div_cancel' hxd).symm
  · simpa using content_quotient hU (by simpa using hUp)

theorem raw_to_weight (h : RawLocal K N L A B C a b)
    (s : RawPrime K N L A B C a b x y X U V W) : 0 < wt K A B C (x,y) := by
  have hx : x/A=X := by rw [s.xeq,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h.a0)]
  have hv : ((K:ℤ)*y-x).toNat/B=V := by
    rw [s.veq,← Nat.cast_mul,Int.toNat_natCast,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h.b0)]
  have hw : (F K x y).toNat/C=W := by
    rw [s.feq,← Nat.cast_mul,Int.toNat_natCast,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h.c0)]
  rw [wt_pos,hx,s.ueq,Int.toNat_natCast,hv,hw]
  exact ⟨⟨⟨s.xp,s.yp⟩,s.up⟩,s.vp,s.wp⟩

theorem positive_iff_witness (h : RawLocal K N L A B C a b) (hh : 0<H) :
    0 < mass K L A B C a b t η H ↔
    ∃ x y X U V W : ℕ, Inside t η ((x:ℝ)/H) ((y:ℝ)/H) ∧
      RawPrime K N L A B C a b x y X U V W := by
  constructor
  · intro hm
    obtain ⟨⟨x,y⟩,hz,hp⟩ := exists_positive_term (box L a b t η H) (wt K A B C) hm
    obtain ⟨hx,hy,hi⟩ := (mem_box hh).mp hz
    exact ⟨x,y,_,_,_,_,hi,weight_to_raw h hx hy hp⟩
  · rintro ⟨x,y,X,U,V,W,hi,s⟩
    have mem := (mem_box hh).mpr ⟨s.xc,s.yc,hi⟩
    exact (raw_to_weight h s).trans_le
      (Finset.single_le_sum (f:=wt K A B C) (fun z _ => wt_nonneg _ _ _ _ z) mem)

/-- The exact finite sum whose positivity remains to be proved analytically. -/
def PositiveMass (K : ℕ) : Prop :=
  ∀ N L A B C a b : ℕ, RawLocal K N L A B C a b →
    ∀ t η : ℚ, Strict K t η →
      ∃ H : ℝ, 0<H ∧ 0 < mass K L A B C a b t η H

theorem positive_iff_original (K : ℕ) : PositiveMass K ↔ OriginalP K := by
  constructor
  · intro hp N L A B C a b h t η ht
    obtain ⟨H,hh,hm⟩ := hp _ _ _ _ _ _ _ h t η ht
    exact ⟨H,hh,(positive_iff_witness h hh).mp hm⟩
  · intro hp N L A B C a b h t η ht
    obtain ⟨H,hh,hw⟩ := hp _ _ _ _ _ _ _ h t η ht
    exact ⟨H,hh,(positive_iff_witness h hh).mpr hw⟩

theorem point_input_of_mass (hp : ∀ K : ℕ, 32≤K → 4∣K → PositiveMass K)
    (ht : EightClassTransfer) : Reciprocal.PointInput :=
  point_input (input_of_original (fun K hk h4 =>
    (positive_iff_original K).mp (hp K hk h4))) ht

theorem threshold_of_mass (hp : ∀ K : ℕ, 32≤K → 4∣K → PositiveMass K)
    (ht : EightClassTransfer) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  Reciprocal.threshold_five_of_points (point_input_of_mass hp ht)

end G5.AstraCount
end
#print axioms G5.AstraCount.mem_box
#print axioms G5.AstraCount.weight_to_raw
#print axioms G5.AstraCount.positive_iff_witness
#print axioms G5.AstraCount.positive_iff_original
#print axioms G5.AstraCount.point_input_of_mass
#print axioms G5.AstraCount.threshold_of_mass
#print G5.AstraCount.PositiveMass
#print DotsTerminal.EightClassTransfer
