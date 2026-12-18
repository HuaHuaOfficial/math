import ReceiverCMJet

/-! RR19c. Apply the common polynomial chart to an actual additive
functional of the same elliptic point family, if such a chart is given.
Input is not nonvanishing, nor a point on the desired rational branch.
The output is a signed sum on one primitive fibre, not descent to Q. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace DotsCurve.Center.Receiver.CM.QSeries.Jet
open Tate IsUltrametricDist AstraSelmer G5.AstraFrob
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {n N : ℕ} {m : ℚ}
    (τ : ℕ → Disk A n ≃ Disk A n) (F : Disk A n → K₂)

/-- Specialize a cleared numerator on same-chart integral arguments.
The unit check is on the actual CM denominator, not just a cusp unit. -/
theorem disk_compare (hN : supports m N) (hz : N ≠ 0) (hb : ∀ j, ‖F j‖≤1)
    {P Q : FormRing} (hs : Separated (P-tree (tame N).toList * Q))
    (hq : cusp P = PowerSeries.map PadicInt.toZMod (primitive m N) * cusp Q)
    (j : Disk A n) (hd : ‖onDisk τ F j Q‖ = 1)
    (x : K₂) (hx : ‖onDisk τ F j P - x * onDisk τ F j Q‖ ≤ 1/2) :
    ‖sieve τ (eisA K₂) (eisB K₂) F (tame N).toList j - x‖ ≤ 1/2 := by
  have he : cusp (P-tree (tame N).toList * Q)=0 := by
    rw [map_sub,map_mul,full,hq,compare hN hz,sub_self]
  have hi : ‖onDisk τ F j (P-tree (tame N).toList * Q)‖ ≤ 1/2 :=
    separate _ hs he _ (walk_bdd τ F hb j)
  rw [map_sub,map_mul] at hi
  have hi' := sub_norm_le hi hx
  rw [sub_sub_sub_cancel_left,←sub_mul,norm_mul,hd,mul_one] at hi'
  rw [norm_sub_rev,←(show ∀ y z : K₂, x-y+(y-z)=x-z by intros;ring) (onDisk τ F j (tree (tame N).toList))
    (sieve τ (eisA K₂) (eisB K₂) F (tame N).toList j)]
  exact add_norm_le hi' (disk_tree τ F hb _ (fun _ h => tame_odd (Finset.mem_toList.mp h)) j)

def twin (n : ℕ) : Disk A (n+1) ≃ Disk A (n+1) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (flip (n+1)))

variable (a : ClassGroup A → ℤ_[2])

omit [Fintype (ClassGroup A)] in
theorem twin_shift (d : Disk A (n+1)) :
    coord a (twin n d) + 2^n = coord a d := by
  change red (n+1) (a d.1) - Dyadic.digit (n+1) (flip (n+1)*d.2) + 2^n =
    red (n+1) (a d.1) - Dyadic.digit (n+1) d.2
  rw [digit_mul,Half.flip_half]
  ring

def halfRow (G : Disk A (n+1) → K₂) (d : Disk A (n+1)) :=
  (G d-G (twin n d))/2

theorem half_eq (G : Disk A (n+1) → K₂) :
    groupAt a (halfRow G) = oddPart (groupAt a G) := by
  funext j
  have h : groupAt a G (j+2^n) = groupAt a (G ∘ twin n) j := by
    unfold groupAt
    rw [← Equiv.sum_comp (twin n)]
    apply Finset.sum_congr rfl
    intro d _
    have hc : coord a (twin n d)=j+2^n ↔ coord a d=j := by
      constructor
      · intro hv
        rw [←twin_shift a d,hv,add_assoc,twoHalf,add_zero]
      exact fun hv => add_right_cancel (show coord a (twin n d)+2^n=(j+2^n)+2^n by
        rw [twin_shift,hv,add_assoc,twoHalf,add_zero])
    simp only [hc,Function.comp_apply]
  rw [oddPart,h,groupAt,groupAt,groupAt,←Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by by_cases hs : coord a d=j <;> simp [hs,halfRow]

theorem reversed (G : Disk A (n+1) → K₂) : ReverseSign (groupAt a (halfRow G)) := by
  rw [half_eq]
  intro j
  rw [oddPart,oddPart,add_assoc,twoHalf,add_zero]
  ring

theorem propagate {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)} {b : ℕ → ℤ_[2]}
    (G : Disk A (n+1) → K₂) (u v : ℕ → K₂) (rs : List ℕ)
    (ht : ∀ r ∈ rs, ∀ j, coord a (τ r j) = coord a j + red (n+1) (b r)) :
    ReverseSign (groupAt a (sieve τ u v (halfRow G) rs)) := by
  induction rs with
  | nil => exact reversed a G
  | cons r rs ih =>
    have hi := ih (fun p hp => ht _ (List.mem_cons_of_mem _ hp))
    let Z := sieve τ u v (halfRow G) rs
    have hg (j : M (n+1)) :
        groupAt a (step (τ r) (u r) (v r) Z) j =
        groupAt a Z j - u r * groupAt a Z (j-red (n+1) (b r)) +
          v r * groupAt a Z (j-red (n+1) (b r)-red (n+1) (b r)) := by
      have hr := ht r List.mem_cons_self
      rw [← group_pull a hr Z j,←group_pull a hr Z (j-red (n+1) (b r)),
        ←group_pull a hr (pull (τ r) Z) j]
      unfold groupAt step
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by by_cases h : coord a d=j <;> simp [h]
    intro j
    change groupAt a (step (τ r) (u r) (v r) Z) (j+2^n) =
      -groupAt a (step (τ r) (u r) (v r) Z) j
    change ReverseSign (groupAt a Z) at hi
    rw [hg,hg]
    simp only [show ∀ x : M (n+1), x+2^n-red (n+1) (b r)=x-red (n+1) (b r)+2^n
      by intro x;ring,hi _]
    ring

def fibrePoint (Y : Disk A n → Geom m) (t : M n) : Geom m :=
  ∑ d, if coord a d=t then Y d else 0

theorem signed {Y : Disk A (n+1) → Geom m} (logE : Geom m →+ K₂)
    (θ : AddChar (M (n+1)) K₂) (ht : trSum θ a (halfRow (logE ∘ Y)) ≠ 0) :
    trSum θ a (logE ∘ Y) ≠ 0 ∧
    ∃ t, ∀ k : ℕ, 0 < k →
      k • (fibrePoint a Y t - fibrePoint a Y (t+2^n)) ≠ 0 := by
  let G := groupAt a (logE ∘ Y)
  rw [←count_fibre,half_eq] at ht
  have hu : Tate.integral θ (oddPart G) 1 ≠ 0 := by
    simpa only [Tate.integral,mul_one] using ht
  rw [higher] at hu
  refine ⟨?_,?_⟩
  · rw [←count_fibre]
    simpa only [Tate.integral,mul_one] using right_ne_zero_of_mul hu
  obtain ⟨t,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hn : G t - G (t+2^n) ≠ 0 :=
    left_ne_zero_of_mul (show (G t-G (t+2^n)) * (2:K₂)⁻¹ ≠ 0 by
      rw [←div_eq_mul_inv]; exact right_ne_zero_of_mul h.2)
  have hi (z : M (n+1)) : logE (fibrePoint a Y z) = G z := by
    simp [fibrePoint,G,groupAt,apply_ite logE]
  refine ⟨t,fun k hk hzero => ?_⟩
  have he := congrArg logE hzero
  rw [map_nsmul,map_sub,hi,hi,map_zero,nsmul_eq_mul] at he
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hn he

variable {p q : ℕ} {π : A →+* ZMod N} {f : Form p N} [NeZero N]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ x, σ (o.i x) = incl (S.e x))
    (B : Reps A N q) (hd : 2∣N) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hσ hd hm hu

theorem nonzero (hN : supports m N)
    (D : Fibre S.e o (n+1)) {b : ℕ → ℤ_[2]}
    {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+1) (b r))
    (hk : charge b (tame N).toList < 2^n)
    (P Q : FormRing) (hs : Separated (P-tree (tame N).toList * Q))
    (hq : cusp P = PowerSeries.map PadicInt.toZMod (primitive m N) * cusp Q)
    (Y : PairClass → Geom m) (logE : Geom m →+ K₂) (L : ℕ → ℤ)
    (hunit : ∀ d, ‖onDisk τ (Return.picked σ ∘ D.genuine π B) d Q‖=1)
    (hread : ∀ d, ‖onDisk τ (Return.picked σ ∘ D.genuine π B) d P -
      sieve τ (fun r => (L r:K₂)/r) (fun _ => 0)
        (halfRow (logE ∘ Y ∘ D.genuine π B)) (tame N).toList d *
        onDisk τ (Return.picked σ ∘ D.genuine π B) d Q‖ ≤ 1/2) :
    ∃ θ : AddChar (M (n+1)) K₂, θ.IsPrimitive ∧
      trSum θ a (logE ∘ Y ∘ D.genuine π B) ≠ 0 ∧
      ∃ t, ∀ k : ℕ, 0 < k →
        k • (fibrePoint a (Y ∘ D.genuine π B) t -
          fibrePoint a (Y ∘ D.genuine π B) (t+2^n)) ≠ 0 := by
  have hi (d : Disk A (n+1)) : ‖(Return.picked σ ∘ D.genuine π B) d‖≤1 :=
    (Return.crossed o S hσ hm hd D B d).1.le
  obtain ⟨θ,hθ,h⟩ := Return.enough a S o hσ B hd hm hu D hb ht hk
    (u:=fun r => (L r:K₂)/r) (v:=fun _ => 0)
    (halfRow (logE ∘ Y ∘ D.genuine π B))
    (fun d => disk_compare τ _ hN (NeZero.ne _) hi hs hq d (hunit d) _ (hread d))
    (propagate a _ _ _ _ (fun r hr => ht _ (Finset.mem_toList.mp hr)))
  exact ⟨θ,hθ,signed a logE θ h⟩

#print axioms disk_compare
#print axioms half_eq
#print axioms propagate
#print axioms signed
#print axioms nonzero

end DotsCurve.Center.Receiver.CM.QSeries.Jet