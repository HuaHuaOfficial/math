import ReciprocalSums.Modularity.RedeemFix
import ReciprocalSums.PrincipalSeries.Join
import ReciprocalSums.HeckeOperators.Slash

/-! Recover the full odd primitive from a true odd Euler source.
Only the primitive with *all* exceptional primes removed is passed
to the Honda integrality and algebraicity theorems. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Redeem
open UpperHalfPlane Filter ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector
  CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups
variable {N q : ℕ} {F : ℍ → ℂ}

open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens ReciprocalSums.EllipticCurves.Center.Receiver.CM
open CM.QSeries PeriodPair ReciprocalSums.ComplexMultiplication.Analytic CM.Return.Landing
open scoped Real
variable {m : ℚ} {b : ℕ → ℤ} {L : PeriodPair} {α β : ℂ}
  (P : Mark L α β) {M : ℕ} {G : AddSubgroup ℂ}

def stream (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (z : ℍ) : ℂ :=
  eichler m N b z

lemma stream_cut (m : ℚ) [hq : Fact q.Prime] (hb : Allow N b) (hqN : q∣N) :
    stream m N (trim b [q]) =
      fun z => stream m N b z - ((b q:ℂ)/q)*stream m N b (node q none z) := by
  funext z
  change eichlerDisk m N (trim b [q]) (cuspQ z) =
    eichlerDisk m N b (cuspQ z) - ((b q:ℂ)/q)*eichlerDisk m N b (cuspQ (node q none z))
  rw [disk_cut m hb hqN (cuspQ_small z)]
  have he : cuspQ (node q none z) = (cuspQ z)^q := by
    change Complex.exp (2 * π * Complex.I * ((q:ℂ)*(z:ℂ))) =
      Complex.exp (2 * π * Complex.I * (z:ℂ)) ^ q
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [he]

lemma deleted [hq : Fact q.Prime] (hb : Allow N b) (hqN : q∣N)
    (hf : stream m N b ∈ mild) (h : AdditiveLaw M (stream m N b)) :
    stream m N (trim b [q]) ∈ mild ∧ AdditiveLaw (M*q) (stream m N (trim b [q])) := by
  rw [stream_cut m hb hqN]
  refine ⟨mild.sub_mem hf (mild_scale (mild_node (p:=q) hf none) _), ?_⟩
  intro γ hγ
  rw [Nat.cast_mul] at hγ
  obtain ⟨κ,hκ,_,he⟩ := dilate q (M:ℤ) γ hγ
  obtain ⟨u,hu⟩ := h γ (dvd_trans (dvd_mul_right _ _) hγ)
  obtain ⟨v,hv⟩ := h κ hκ
  refine ⟨u - ((b q:ℂ)/q)*v, fun z => ?_⟩
  dsimp only
  rw [hu,he,hv]
  ring

def restoration (G : AddSubgroup ℂ) (t : ℂ) (F : ℍ → ℂ) : Prop :=
  ∃ M c : ℕ, 0<M ∧ 0<c ∧ ReciprocalSums.ModularForms.Projector.law M G (fun z => (c:ℂ)*(t*F z))

lemma single [hq : Fact q.Prime] {t : ℂ} (hb : Allow N b) (hqN : q∣N)
    (hc : |b q| < (q:ℤ)) (hM : 0<M)
    (hf : stream m N b ∈ mild) (h : AdditiveLaw M (stream m N b))
    (hs : restoration G t (stream m N (trim b [q]))) :
    restoration G t (stream m N b) := by
  obtain ⟨R,c,hR,hc',hr⟩ := hs
  let J := M * R * q^2
  have hq' := hq.out.pos
  have hj : 0<J := by unfold J; positivity
  have hlf : (M:ℤ) ∣ (J:ℤ) := by
    exact_mod_cast (show M ∣ J from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hlr : (R:ℤ) ∣ (J:ℤ) := by
    exact_mod_cast (show R ∣ J from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  let U := fun z => (c:ℂ) * (t * stream m N b z)
  have hu : U ∈ mild := mild_scale (mild_scale hf t) c
  have ha : AdditiveLaw J U := by
    intro γ hγ
    exact ((h.scaled t).scaled c) γ (hlf.trans hγ)
  have he : erase q (b q) 0 U = fun z =>
      (q:ℂ)*((c:ℂ)*(t*stream m N (trim b [q]) z)) := by
    funext z
    rw [stream_cut m hb hqN]
    simp only [erase,U,Int.cast_zero,zero_mul,add_zero]
    have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq'.ne'
    field_simp
  have hep : ReciprocalSums.ModularForms.Projector.law J G (erase q (b q) 0 U) := by
    rw [he]
    intro γ hγ z
    rw [← mul_sub, ← nsmul_eq_mul]
    exact G.nsmul_mem (hr γ (hlr.trans hγ) z) q
  obtain ⟨k,hk,hl⟩ := redeem hu ha hj (dvd_mul_left _ _) hep (by simpa using hc)
  refine ⟨J,k*c,hj,mul_pos hk hc',?_⟩
  simpa only [U,Nat.cast_mul,mul_assoc] using hl

lemma stream_empty (m : ℚ) (h : ∀ p : ℕ, p.Prime → p ∣ N → b p = 0) :
    stream m N b = form m N := by
  funext z
  unfold stream form eichler eichlerDisk
  apply tsum_congr
  intro n
  unfold coeff
  rw [a_congr m b 0 N n (fun p hp hd => h p (Nat.mem_primeFactors.mp hp).1 hd)]

theorem undo (hm : WP.lam L α β=(m:ℂ)) (hN : 0<N) (hs : supports m N)
    (s : List ℕ) (hp : ∀ q ∈ s, Nat.Prime q ∧ q ∣ N)
    (hz : ∀ q : ℕ, q.Prime → q ∣ N → q ∉ s → b q = 0)
    (hb : Allow N b) (hb' : ∀ q : ℕ, q.Prime → q ∣ N → |b q| < (q:ℤ))
    (hM : 0<M) (hf : stream m N b ∈ mild) (h : AdditiveLaw M (stream m N b)) :
    restoration L.lattice.toAddSubgroup ((amp m N:ℂ)/P.r) (stream m N b) := by
  induction s generalizing M b with
  | nil =>
    have hx := stream_empty m (fun p h₁ h₂ => hz p h₁ h₂ (by simp))
    rw [hx] at hf h ⊢
    obtain ⟨c,hc,hc'⟩ := (actual_algebraicity P hm hN hs hM hf h).integral
      (h.scaled ((amp m N:ℂ)/P.r))
    exact ⟨M,c,hM,hc,hc'⟩
  | cons q s ih =>
    obtain ⟨hq,hqN⟩ := hp q (List.mem_cons_self ..)
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨hf',ha'⟩ := deleted hb hqN hf h
    refine single hb hqN (hb' q hq hqN) hM hf h
      (ih (fun p h' => hp p (List.mem_cons_of_mem _ h')) ?_ (allow_trim hb [q]) ?_
        (mul_pos hM hq.pos) hf' ha')
    · intro p h₁ h₂ h₃
      by_cases he : p=q
      · simp [trim,he]
      · simp [trim,he,hz p h₁ h₂ (by simp [he,h₃])]
    · intro p h₁ h₂
      have hpos : (0:ℤ) < p := by exact_mod_cast h₁.pos
      simp only [trim]
      split
      · simpa using hpos
      · exact hb' p h₁ h₂

/-- This is a *stronger* source than cofinite matching.  It explicitly
keeps the true coefficients at every odd bad place, and assumes no
lattice or parametrization. -/
def OddSource (m : ℚ) : Prop :=
  let F := stream m (bad m) (trim (residue m) [2])
  F ∈ mild ∧ ∃ M : ℕ, 0<M ∧ AdditiveLaw M F

theorem narrow {k : ℕ} {ε : ℚ} (s : Sample k ε m) (hm : WP.lam L α β = (m:ℂ))
    (hs : OddSource m) : Narrow P m := by
  let N := bad m
  let b := trim (residue m) [2]
  have hN : 0 < N := bad_pos s.gates.1.ne' s.gates.2.1.ne
  have hb : Allow N b := allow_trim (residue_allow _ _) [2]
  have hc (q : ℕ) (hp : q.Prime) (_ : q ∣ N) : |b q| < (q:ℤ) := by
    haveI : Fact q.Prime := ⟨hp⟩
    have hq : (1:ℤ) < q := by exact_mod_cast hp.one_lt
    unfold b trim
    split
    · rw [abs_zero]; omega
    · exact lt_of_le_of_lt (strict_bad m) hq
  obtain ⟨hf,M,hM,h⟩ := hs
  obtain ⟨R,c,hR,hc',hr⟩ := undo P hm hN (fun _ _ hx => hx) N.primeFactors.toList
    (fun q hq => by
      have hh := Nat.mem_primeFactors.mp (Finset.mem_toList.mp hq)
      exact ⟨hh.1,hh.2.1⟩)
    (fun q hp hd hn => (hn (Finset.mem_toList.mpr
      (Nat.mem_primeFactors.mpr ⟨hp,hd,hN.ne'⟩))).elim) hb hc hM hf h
  let t := ((amp m N:ℂ)/P.r)
  refine from_odd (δ:=(c:ℚ)*amp m N) s P hR
    (mul_ne_zero (Nat.cast_ne_zero.mpr hc'.ne') (amp_ne m hN)) hr
    (f:=fun n => (c:ℂ)*(t*coeff m N b n)) ?_ ?_
  · intro z
    refine (((absolutely m hb (cuspQ_small z)).hasSum.mul_left t).mul_left (c:ℂ)).congr_fun ?_
    intro n
    simp only [cuspQ,qt,mul_assoc]
  · intro n hn
    have he : coeff m N b n = coeff m N (residue m) n := by
      unfold coeff
      rw [a_congr m b (residue m) N n]
      intro p hp _
      have hne : p ≠ 2 := by
        rintro rfl
        exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hp).2.1)
      simp [b,trim,hne]
    rw [he]
    unfold t N
    push_cast
    ring


open ModularForm CM.AxisPair CM.AxisPair.HomeLevel CM.Return.Landing
open scoped Manifold ModularForm

/-- Strip all even coefficients without imposing values at *any* even index. -/
theorem primitive_odd (hM : 0<M) {f : ℕ → ℂ} (hf : series f F)
    (hF : F ∈ mild) (h : AdditiveLaw M F)
    (ho : ∀ n : ℕ, Odd n → f n = coeff m (bad m) (residue m) n) :
    OddSource m := by
  let H := fun z : ℍ => F z - F (halfTurn z)
  have hH : H ∈ mild := by
    have he : halfTurn = ReciprocalSums.ModularForms.Projector.shift (1 : Fin 2) := by
      funext z
      apply UpperHalfPlane.ext
      simp [halfTurn, ReciprocalSums.ModularForms.Projector.shift]
    exact mild.sub_mem hF (by rw [he]; exact translated hF (by decide : 0 < 2) (1:Fin 2))
  have ha : AdditiveLaw ((2*M)^2) H := by
    intro γ hg
    have hd : (M:ℤ) ∣ (((2*M)^2:ℕ):ℤ) := by
      exact_mod_cast dvd_pow (dvd_mul_left M 2) (by decide : 2 ≠ 0)
    obtain ⟨κ,hκ,eκ⟩ := half_lift (dvd_mul_right 2 M) hg
    obtain ⟨u,hu⟩ := h γ (hd.trans hg)
    obtain ⟨v,hv⟩ := h κ (hd.trans hκ)
    refine ⟨u-v, fun z => ?_⟩
    unfold H
    rw [hu,← eκ,hv]
    ring
  have he : stream m (bad m) (trim (residue m) [2]) = fun z => (2:ℂ)⁻¹ * H z := by
    funext z
    dsimp only [H]
    rw [odd_read (c:=1) hf (fun n hn => by rw [one_mul]; exact ho n hn)
      (bad_even m) (residue_allow _ _)]
    unfold line arg stream
    rw [mul_one,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  unfold OddSource
  rw [he]
  exact ⟨mild_scale hH _,(2*M)^2,by positivity, ha.scaled _⟩

/-- Input expected from the *full odd* Euler recipe for the original
Legendre equation.  It is not the cofinite statement Cusp.Weak. -/
def OddForm (m : ℚ) : Prop :=
  ∃ (M : ℕ) (g : CuspForm (Gamma1 M) 2), 0<M ∧
    ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp.Trivial M g ∧
    ∀ n : ℕ, Odd n → (qExpansion 1 (g:ℍ→ℂ)).coeff n =
      (QSeries.a m (bad m) (residue m) n:ℂ)

theorem odd_form (h : OddForm m) : OddSource m := by
  obtain ⟨M,g,hM,ht,hg⟩ := h
  haveI : NeZero M := ⟨hM.ne'⟩
  have hi (γ : SL(2,ℤ)) := CuspFormClass.zero_at_infty_slash g γ
  have hh : MDiff (g:ℍ→ℂ) := CuspFormClass.holo g
  have h1 : ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp.Chart 1 (g:ℍ→ℂ) := by
    refine ⟨one_pos, hh, SlashInvariantFormClass.periodic_comp_ofComplex g ?_, ?_⟩
    · simp [strictPeriods_Gamma1]
    · simpa using hi 1
  have hF := h1.mild_of_all (fun γ => ⟨M,ht.all_charts (NeZero.pos M) hh hi γ⟩)
  refine primitive_odd (f:=ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp.b 1 g)
    hM ?_ hF (h1.translation ht) ?_
  · intro z
    simpa only [Function.Periodic.qParam, qt, Complex.ofReal_one, div_one]
      using h1.primitive_sum z
  · intro n hn
    simp only [ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp.b, Complex.ofReal_one, hg n hn, one_mul, coeff]

theorem form_narrow {k : ℕ} {ε : ℚ} (s : Sample k ε m) (hm : WP.lam L α β = (m:ℂ))
    (hs : OddForm m) : Narrow P m := narrow P s hm (odd_form hs)


end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Redeem
