import ReciprocalSums.LocalRamification.RamLocal

/-! Descend along the actual dyadic roots. An anti-affine point has x on
the preceding level, and a signed y.  The latter excludes unit X by the
strictly finer value group at the next level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate (two_norm)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]

variable {n:ℕ} {ζ x y:A₂} {g f:G₂}

def held (ζ x:A₂) : Prop := ∀g∈inertia,g ζ=ζ → g x=x

theorem held.same (hx:held ζ x) (hg:g∈inertia) (hf:f∈inertia)
    (he:g ζ=f ζ) : g x=f x := by
  have h:=hx (f⁻¹*g) (inertia.mul_mem (inertia.inv_mem hf) hg) (by
    rw [AlgEquiv.mul_apply,he,←AlgEquiv.mul_apply,inv_mul_cancel];rfl)
  have h' := congrArg (fun z:A₂=>f z) h
  change f ((f⁻¹*g) x)=f x at h'
  rwa [←AlgEquiv.mul_apply,←mul_assoc,mul_inv_cancel,one_mul] at h'

theorem root_flip (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) :
    ∃g∈inertia,g ζ= -ζ := by
  have hp:=minpoly.aeval L ζ
  rw [cyclotomic_minpoly hζ,map_add,map_pow,Polynomial.aeval_X,map_one] at hp
  obtain ⟨g,hg,hr⟩:=spin hζ (2^(n+1)+1) ⟨2^n,by ring⟩
  rw [pow_succ,eq_neg_of_add_eq_zero_left hp,neg_one_mul] at hr
  exact ⟨g,hg,hr⟩

theorem prior (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) :
    IsPrimitiveRoot (ζ^2) (2^(n+1):ℕ) :=
  hζ.pow (by positivity) (by rw [pow_succ' 2 (n+1)])

theorem gap_down (hζ:IsPrimitiveRoot ζ (2^(n+1):ℕ)) (hx:held ζ x)
    (hs:‖evaluate2 x‖<1) : ‖evaluate2 x‖^(2^n:ℕ) ≤ 1/2 := by
  induction n generalizing ζ x with
  | zero =>
    have he:IsPrimitiveRoot ζ 2:=by simpa using hζ
    obtain ⟨f,hf⟩:=arithmetic_frob
    have hL:x∈L:=in_L.mpr (fun g hg=>hx g hg (by rw [he.eq_neg_one_of_two_right,map_neg,map_one]))
    rw [pow_zero,pow_one]
    exact (real_lift hf).small (⟨x,hL⟩:L) hs
  | succ n ih =>
    obtain ⟨τ,hτ,he⟩:=root_flip hζ
    have ht:held (ζ^2) (x*τ x) := by
      intro g hg hz
      rw [map_pow] at hz
      rw [map_mul]
      change g x*(g*τ) x=x*τ x
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h|h
      · have h' := hx.same (inertia.mul_mem hg hτ) hτ
          (by rw [AlgEquiv.mul_apply,he,map_neg,h])
        rw [h',hx g hg h]
      · have h' := hx (g*τ) (inertia.mul_mem hg hτ)
          (by rw [AlgEquiv.mul_apply,he,map_neg,h,neg_neg])
        rw [h',hx.same hg hτ (h.trans he.symm),mul_comm]
    have hm:‖evaluate2 (x*τ x)‖=‖evaluate2 x‖^2:=by rw [map_mul,norm_mul,gal_norm,sq]
    have h:=ih (prior hζ) ht (by rw [hm];exact pow_lt_one₀ (norm_nonneg _) hs (by decide))
    rwa [hm,←pow_mul,←pow_succ'] at h

theorem signed_gap (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) {u:A₂}
    (hu:held (ζ^2) (u/ζ-1)) : 1/2 < ‖evaluate2 u-1‖ := by
  let r:=‖evaluate2 ζ-1‖
  have hr:r^(2^(n+1):ℕ)=1/2:=radius hζ
  have hp:0<r:=lt_of_le_of_ne (norm_nonneg _) (fun e=>by
    rw [←e,zero_pow (show (2:ℕ)^(n+1)≠0 by positivity)] at hr
    norm_num at hr)
  have hl:r<1 := by
    by_contra! h
    have :=one_le_pow₀ (n:=(2:ℕ)^(n+1)) h
    linarith
  have ht:1/2<r^(2^n:ℕ) := by
    rw [←hr]
    exact pow_lt_pow_right_of_lt_one₀ hp hl
      (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (Nat.lt_succ_self n))
  have hupp:r^(2^n:ℕ)≤r:=by
    simpa using pow_le_pow_of_le_one hp.le hl.le (show 1≤(2:ℕ)^n by exact Nat.one_le_pow _ _ (by decide))
  have hone:‖evaluate2 ζ‖=1 := by
    have he:1+(evaluate2 ζ-1)=evaluate2 ζ:=by ring
    have h:=norm_dominates (a:=(1:C₂)) (b:=evaluate2 ζ-1)
      (by rw [norm_one];exact hl)
    rwa [he,norm_one] at h
  have hz:evaluate2 ζ≠0:=norm_pos_iff.mp (by rw [hone];norm_num)
  by_contra! h
  have he:‖evaluate2 (u/ζ-1)‖=r := by
    rw [map_sub,map_div₀,map_one,div_sub_one hz,norm_div,hone,div_one,
      show evaluate2 u-evaluate2 ζ=(1-evaluate2 ζ)+(evaluate2 u-1) by ring,
      norm_dominates,norm_sub_rev]
    rw [norm_sub_rev (1:C₂)]
    exact h.trans_lt (ht.trans_le hupp)
  have h':=gap_down (prior hζ) hu (he.trans_lt hl)
  rw [he] at h'
  exact ht.not_ge h'

theorem ram_gap (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) {m:C₂}
    (hm:Sat (U m) 1) (P:(E m).Nonsingular (evaluate2 x) (evaluate2 y))
    (hf:∀g∈inertia,g ζ=ζ → g x=x ∧ g y=y)
    (ha:∀g∈inertia,g ζ= -ζ → g x=x ∧ g y= -y) :
    ‖X (evaluate2 x)‖^(2^n:ℕ) ≤ 1/2 ∨ 2 ≤ ‖X (evaluate2 x)‖^(2^n:ℕ) := by
  have hx:held (ζ^2) ((x-1)/4) := by
    intro g hg hz
    rw [map_pow] at hz
    have ex:g x=x:=(sq_eq_sq_iff_eq_or_eq_neg.mp hz).elim
      (fun h=>(hf g hg h).1) (fun h=>(ha g hg h).1)
    rw [map_div₀,map_sub,map_one,map_ofNat,ex]
  have he:evaluate2 ((x-1)/4)=X (evaluate2 x):=by rw [map_div₀,map_sub,map_one,map_ofNat,X]
  have hn:‖X (evaluate2 x)‖≠1:=by
    intro hx1
    have hx0:evaluate2 x-1≠0 := by
      intro h
      simp [X,h] at hx1
    have hs:held (ζ^2) (y/(x-1)/ζ-1) := by
      intro g hg hz
      rw [map_pow] at hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with e|e
      · simp [e,(hf g hg e).1,(hf g hg e).2]
      · simp [e,(ha g hg e).1,(ha g hg e).2]
        rw [neg_div,neg_div_neg_eq]
    apply (signed_gap hζ hs).not_ge
    have id:(evaluate2 (y/(x-1))-1)*X (evaluate2 x)=
        2*Y (evaluate2 x) (evaluate2 y) := by
      rw [map_div₀,map_sub,map_one,X,Y]
      field_simp
      <;> ring
    have hid:=congrArg norm id
    rw [norm_mul,hx1,mul_one,norm_mul,two_norm] at hid
    rw [hid]
    simpa using mul_le_mul_of_nonneg_left (y_bdd P hm.bound hx1.le) (by norm_num : (0:ℝ)≤1/2)
  rcases lt_or_gt_of_ne hn with hs|hs
  · exact Or.inl (by rw [←he];exact gap_down (prior hζ) hx (by rw [he];exact hs))
  · have hi:held (ζ^2) (((x-1)/4)⁻¹) :=
      fun g hg h=>by rw [map_inv₀,hx g hg h]
    have hi':‖evaluate2 (((x-1)/4)⁻¹)‖<1 := by rw [map_inv₀,he,norm_inv];exact inv_lt_one_of_one_lt₀ hs
    have h:=gap_down (prior hζ) hi hi'
    rw [map_inv₀,he,norm_inv,inv_pow,one_div] at h
    exact Or.inr ((inv_le_inv₀ (by positivity) (by norm_num)).mp h)

end ReciprocalSums.DescentCohomology.LocalTwo.Unram
