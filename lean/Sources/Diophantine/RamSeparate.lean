import DotsRamCenter

/-! Collision of true horizontal CM orbits in the residue field forces
the same discriminant prime. Both embeddings and both periods may vary. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]

private theorem identify {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u v : ℤ} (hu : u≠0) (hv : v≠0)
    (he : (p:ℤ)*u^2=(q:ℤ)*v^2) : p=q := by
  have h : p*u.natAbs^2=q*v.natAbs^2 := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] using congrArg Int.natAbs he
  by_contra hn
  have k := congrArg (fun t : ℕ => t.factorization p) h
  have hu' := Int.natAbs_ne_zero.mpr hu
  have hv' := Int.natAbs_ne_zero.mpr hv
  change (p*u.natAbs^2).factorization p = (q*v.natAbs^2).factorization p at k
  rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hu'),
    Nat.factorization_mul hq.ne_zero (pow_ne_zero 2 hv'),
    hp.factorization,hq.factorization,Nat.factorization_pow,Nat.factorization_pow] at k
  simp [hn] at k
  omega

theorem Tag.same {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    {z : K₂} (h : Tag p d z) (g : Tag q d z) : p=q := by
  obtain ⟨a,b,hb,he,ha⟩ := h
  obtain ⟨c,d',hd,hf,hc⟩ := g
  have nz : z ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2≠0),mul_zero,zero_sub] at ha
    exact (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2:K₂)≠0))) ha.symm
  have hh := Int.cast_injective (α:=K₂)
    (mul_right_cancel₀ nz (sub_left_inj.mp (ha.symm.trans hc)))
  subst c
  exact identify hp hq hb hd (add_left_cancel (he.trans hf.symm))

private theorem step {a b c d : K₂}
    (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (hs : b^2=a*((a+48)*b+4096))
    (ht : d^2=c*((c+48)*d+4096)) :
    ‖b-d‖ ≤ ‖a-c‖ * max ‖a-c‖ (1/2) := by
  have he : (b-d)*(b*d+4096*c) =
      (a-c)*((a-c+2*c+48)*b*d+4096*d) := by
    linear_combination d*hs - b*ht
  have hu : ‖b*d+4096*c‖=1 := by
    have hn : ‖4096*c‖ < ‖b*d‖ := by
      rw [norm_mul,norm_mul,hb,hc,hd,Tate.dyadic_norm]
      norm_num
    rw [norm_add_eq_max_of_norm_ne_norm hn.ne',max_eq_left hn.le,norm_mul,hb,hd,mul_one]
  have hb' : ‖b-d‖ = ‖(b-d)*(b*d+4096*c)‖ := by rw [norm_mul,hu,mul_one]
  rw [hb',he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply add_norm_le
  · rw [norm_mul,norm_mul,hb,hd,mul_one,mul_one]
    apply add_norm_le
    · exact add_norm_le (le_max_left _ _) (by rw [norm_mul,two_norm,hc,mul_one];exact le_max_right _ _)
    exact le_trans (by linarith [forty_norm] : ‖(48:K₂)‖ ≤ 1/2) (le_max_right _ _)
  rw [norm_mul,hd,mul_one,Tate.dyadic_norm]
  exact le_trans (by norm_num : (1:ℝ)/4096 ≤ 1/2) (le_max_right _ _)

theorem separate {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {a b : K₂} (ha : Fingerprint p a) (hb : Fingerprint q b)
    (hm : ‖a-b‖<1) : p=q := by
  obtain ⟨m,x,hx,h₀,hx₁,sx,px,tx⟩ := ha
  obtain ⟨n,y,hy,g₀,hy₁,sy,py,ty⟩ := hb
  let f := fun i : ℕ => ‖x i-y i‖
  have hd (i : ℕ) : f (i+1) ≤ f i * max (f i) (1/2) :=
    step (hx₁ _) (hy₁ _) (hy₁ _) (sx i) (sy i)
  have h1 : f 0 < 1 := by simpa only [f,h₀,g₀] using hm
  have hn (i:ℕ) : 0 ≤ f i := norm_nonneg _
  have h2 (i:ℕ) : f i ≤ f 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact (hd i).trans ((mul_le_of_le_one_right (hn i)
        (max_le (ih.trans h1.le) (by norm_num))).trans ih)
  have hp₀ : f (m*n)=f 0 := by
    unfold f
    rw [px,mul_comm m n,py]
  have hz : f 0 = 0 := by
    by_contra hg
    have h3 := (hd 0).trans_lt (mul_lt_of_lt_one_right
      (lt_of_le_of_ne (hn 0) (Ne.symm hg)) (max_lt h1 (by norm_num)))
    have h4 (i:ℕ) : f (i+1)<f 0 := by
      induction i with
      | zero => exact h3
      | succ i ih => exact (hd (i+1)).trans_lt ((mul_le_of_le_one_right (hn _)
          (max_le (h2 _ |>.trans h1.le) (by norm_num))).trans_lt ih)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hx hy).ne'
    rw [hk] at hp₀
    exact (h4 k).ne hp₀
  have hxy : x=y := funext fun i =>
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((h2 i).trans_eq hz) (hn i)))
  subst y
  have H := ty m hx
  rw [mul_comm n m] at H
  exact Tag.same hp hq (tx n hy) H

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.Tag.same
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.separate
