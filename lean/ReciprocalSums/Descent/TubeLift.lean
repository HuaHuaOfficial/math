import ReciprocalSums.Descent.TubeRatio
import ReciprocalSums.Descent.ComplexMultiplication.CMShadow

/-! A finite test in original elliptic coordinates.
No elliptic logarithm or nonzero sign is supplied.  All coordinates
and the unit check must use the same two embeddings, and the group
deletions are done before passing to the tube. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Tube
open ReciprocalSums.Selmer ReciprocalSums.Frobenius _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.Tate IsUltrametricDist
open CM.QSeries CM.QSeries.Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]

variable {K : ℕ} {m ε : ℚ}

theorem sample_bound (S : Sample K ε m) : ‖(1:K₂)-(m:K₂)‖ ≤ 1/4 := by
  have hm : padicValRat 2 (1-m)=4 := by
    obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,h,hy,hm,rfl⟩ := S
    exact (h.input plan hy hm).f.two
  have hn : 1-(m:ℚ_[2]) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast S.gates.2.1.ne.symm)
  rw [← Padic.valuation_ratCast,Rat.cast_sub,Rat.cast_one] at hm
  have he : ‖algebraMap ℚ_[2] K₂ (1-(m:ℚ_[2]))‖ = ‖1-(m:ℚ_[2])‖ :=
    PadicComplex.norm_extends' 2 (1-(m:ℚ_[2]))
  rw [Padic.norm_eq_zpow_neg_valuation hn,hm] at he
  simp only [map_sub,map_one,map_ratCast] at he
  rw [he]
  norm_num

def placePoint (ρ : AA →+* K₂) (m : ℚ) : Geom m →+ Points (m:K₂) :=
  pointHom ρ (by simp [ReciprocalSums.Selmer.ι])

def tag (ρ : AA →+* K₂) (δ : K₂) (P : Geom m) : K₂ :=
  ratio (placePoint ρ m P)/δ

theorem on_sample (S : Sample K ε m) (ρ : AA →+* K₂) {δ : K₂} (hδ : δ≠0) (hδ₁ : ‖δ‖≤1) :
    ∃ G : Geom m →+ K₂, ∀ P : Geom m,
      ‖tag ρ δ P‖ ≤ 1 → ‖G P-tag ρ δ P‖ ≤ 1/2 := by
  obtain ⟨L,hL⟩ := integral_relative (sample_bound S)
  let G := AddMonoidHom.mk' (fun P : Geom m => L (placePoint ρ m P) / δ)
    (by intro P Q; rw [map_add,map_add,add_div])
  refine ⟨G,fun P ht => ?_⟩
  change ‖L (placePoint ρ m P)/δ-ratio (placePoint ρ m P)/δ‖ ≤ 1/2
  rw [tag,norm_div] at ht
  rw [←sub_div,norm_div]
  have hpos := norm_pos_iff.mpr hδ
  rw [div_le_iff₀ hpos] at ht ⊢
  exact (hL _ (ht.trans (by rw [one_mul];exact hδ₁))).trans (by linarith)

variable {A : Type} [CommRing A] [IsDedekindDomain A]
    {n N : ℕ} (τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)) (L : ℕ → ℤ)

def changePoints (Y : Disk A (n+1) → Geom m) : List ℕ → Disk A (n+1) → Geom m
  | [],d => Y d - Y (twin n d)
  | r :: rs,d => r • changePoints Y rs d - L r • changePoints Y rs ((τ r).symm d)

theorem removed (Y : Disk A (n+1) → Geom m) (G : Geom m →+ K₂)
    (rs : List ℕ) (ho : ∀ r ∈ rs, Odd r) (d : Disk A (n+1)) :
    G (changePoints τ L Y rs d) =
      (rs.prod:K₂)*sieve τ (fun r => (L r:K₂)/r) (fun _ => 0)
        (halfRow ((G + G : Geom m →+ K₂) ∘ Y)) rs d := by
  induction rs generalizing d with
  | nil =>
    rw [changePoints,map_sub,List.prod_nil,Nat.cast_one,one_mul]
    change G (Y d)-G (Y (twin n d)) =
      (G (Y d)+G (Y d)-(G (Y (twin n d))+G (Y (twin n d))))/2
    ring
  | cons r rs ih =>
    have hi := ih (fun s hs => ho s (List.mem_cons_of_mem _ hs))
    have hn : r≠0 := by intro e; have h := ho r List.mem_cons_self; simp [e] at h
    have hr : (r:K₂)≠0 := Nat.cast_ne_zero.mpr hn
    rw [changePoints,map_sub,map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul,hi,hi,
      List.prod_cons,Nat.cast_mul]
    simp only [sieve,List.foldr_cons,step,pull,Function.comp_apply,zero_mul,add_zero]
    field_simp
    <;> ring

theorem odd_prod (rs : List ℕ) (ho : ∀ r ∈ rs, Odd r) :
    ‖(rs.prod:K₂)-1‖ ≤ 1/2 := by
  induction rs with
  | nil => norm_num
  | cons r rs ih =>
    have hi := ih (fun s hs => ho s (List.mem_cons_of_mem _ hs))
    obtain ⟨a,ha⟩ := ho r List.mem_cons_self
    have hr := norm_natCast_le_one K₂ r
    rw [List.prod_cons,Nat.cast_mul,show (r:K₂)*rs.prod-1 =
       r*((rs.prod:K₂)-1)+((r:K₂)-1) by ring]
    apply add_norm_le (unit_mul hr hi)
    rw [ha,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,add_sub_cancel_right]
    exact small2 (norm_natCast_le_one _ _)

theorem finite_test (ρ : AA →+* K₂) (δ : K₂) (Y : Disk A (n+1) → Geom m)
    (G : Geom m →+ K₂) (hG : ∀ P : Geom m,
      ‖tag ρ δ P‖≤1 → ‖G P-tag ρ δ P‖ ≤ 1/2)
    (rs : List ℕ) (ho : ∀ r ∈ rs, Odd r) (d : Disk A (n+1))
    (hu : ‖tag ρ δ (changePoints τ L Y rs d)‖ ≤ 1) :
    ‖tag ρ δ (changePoints τ L Y rs d) -
      sieve τ (fun r => (L r:K₂)/r) (fun _ => 0)
        (halfRow ((G + G : Geom m →+ K₂) ∘ Y)) rs d‖ ≤ 1/2 := by
  let e := tag ρ δ (changePoints τ L Y rs d)
  let y := sieve τ (fun r => (L r:K₂)/r) (fun _ => 0) (halfRow ((G + G : Geom m →+ K₂) ∘ Y)) rs d
  have he : ‖e‖ ≤ 1 := hu
  have hy : ‖e-(rs.prod:K₂)*y‖ ≤ 1/2 := by
    rw [norm_sub_rev]
    have h := hG _ hu
    rw [removed τ L Y G rs ho d] at h
    exact h
  have hr := odd_prod rs ho
  have hz : ‖(rs.prod:K₂)*(e-y)‖ ≤ 1/2 := by
    rw [show (rs.prod:K₂)*(e-y) = ((rs.prod:K₂)-1)*e+(e-(rs.prod:K₂)*y) by ring]
    exact add_norm_le (mul_unit hr he) hy
  rwa [norm_mul,unit_half hr,one_mul] at hz

variable [Fintype (ClassGroup A)]
    {p q : ℕ} {π : A →+* ZMod N} {f : Form p N} [NeZero N]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (a : ClassGroup A → ℤ_[2]) (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ x, σ (o.i x) = incl (S.e x))
    (B : Reps A N q) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hσ hm hu

/-- All tests on the point side are now finite coordinates or group sums.
This is a conditional criterion, not a construction of a modular map. -/
theorem witness (s : Sample K ε m) (hN : supports m N)
    (D : Fibre S.e o (n+1)) (ι₀ : AA →+* ℂ) {b : ℕ → ℤ_[2]}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+1) (b r))
    (hk : charge b (tame N).toList < 2^n)
    (P Q : FormRing) (hs : Separated (P-tree (tame N).toList * Q))
    (hq : cusp P = PowerSeries.map PadicInt.toZMod (primitive m N) * cusp Q)
    (Y : PairClass → Geom m) {δ : K₂} (hδ : δ ≠ 0) (hδ₁ : ‖δ‖≤1)
    (hunit : ∀ d, ‖onDisk τ (Return.picked σ ∘ D.genuine π B) d Q‖=1)

    (hread : ∀ d, ‖onDisk τ (Return.picked σ ∘ D.genuine π B) d P -
      tag (σ.comp ι₀) δ (changePoints τ L (Y ∘ D.genuine π B) (tame N).toList d) *
        onDisk τ (Return.picked σ ∘ D.genuine π B) d Q‖ ≤ 1/2) :
    ∃ t, ∀ k : ℕ, 0<k →
      k • (fibrePoint a (Y ∘ D.genuine π B) t -
        fibrePoint a (Y ∘ D.genuine π B) (t+2^n)) ≠ 0 := by
  obtain ⟨G,hG⟩ := on_sample s (σ.comp ι₀) hδ hδ₁
  have hd := hN 2 Nat.prime_two (bad_even m)
  refine (Jet.nonzero a S o hσ B hd hm hu hN D hb ht hk P Q hs hq Y (G + G) L ?_ ?_).choose_spec.2.2
  · exact hunit
  intro j
  have hi (d : Disk A (n+1)) : ‖(Return.picked σ ∘ D.genuine π B) d‖≤1 :=
    (Return.crossed o S hσ hm hd D B d).1.le
  have htest := sub_norm_le (disk_bdd τ _ hi j P)
    ((hread j).trans (by norm_num : (1:ℝ)/2≤1))
  rw [sub_sub_cancel,norm_mul,hunit,mul_one] at htest
  have he := finite_test τ L (σ.comp ι₀) δ (Y ∘ D.genuine π B) G hG (tame N).toList
    (fun _ h => tame_odd (Finset.mem_toList.mp h)) j htest
  have he' := mul_unit he (hunit j).le
  rw [sub_mul] at he'
  have hy := add_norm_le (hread j) he'
  rwa [sub_add_sub_cancel] at hy

end ReciprocalSums.EllipticCurves.Center.Receiver.Tube
