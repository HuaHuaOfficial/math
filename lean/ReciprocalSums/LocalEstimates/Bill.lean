import ReciprocalSums.HigherOrderEstimates.Fix
import ReciprocalSums.LocalEstimates.Margin
import ReciprocalSums.LocalEstimates.Scale

/-! Cost of the two-axis repair, for variable dimension and row count.
Use rate_poly BEFORE raising the common denominator to twice the
number of rows. Merely knowing Q ≤ sqrt (R H) would not suffice.
All arguments below are for the original scale H. -/

open OAI.Erdos3 ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization Finset Filter
open scoped Classical
noncomputable section
namespace ReciprocalSums.LocalEstimates
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600

private theorem log_rate (k : ℕ) :
    ∃ s : ℕ, ∀ (Z : ℝ), 0 ≤ Z → ∀ D : ℕ, D ≤ ⌈2*Real.exp Z⌉₊ →
      (rate k D:ℝ) ≤ Real.exp ((s:ℝ)*(Z+3+s)) := by
  obtain ⟨P,hP⟩ := rate_poly k
  obtain ⟨s,_,h⟩ := exists_natPolynomial_eval_budget P
  refine ⟨s,?_⟩
  intro Z hz D hd
  have hc : (rate k D:ℝ) ≤ ((D:ℝ)+s)^s := by
    have hu := h (Nat.castRingHom ℝ D) (Nat.cast_nonneg _)
    rw [Polynomial.eval₂_hom,hP] at hu
    exact hu
  have hD : (D:ℝ) ≤ Real.exp (Z+3) := by
    have h1 := Real.one_le_exp hz
    calc
      (D:ℝ) ≤ (⌈2*Real.exp Z⌉₊:ℝ) := by exact_mod_cast hd
      _ ≤ 2*Real.exp Z+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ Real.exp Z * Real.exp 3 := by nlinarith [Real.add_one_le_exp (3:ℝ)]
      _ = _ := (Real.exp_add _ _).symm
  have hs : (D:ℝ)+s ≤ Real.exp (Z+3+s) := by
    rw [Real.exp_add]
    have h1 := Real.one_le_exp (by linarith : 0 ≤ Z+3)
    exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) s] :
      (D:ℝ)+s ≤ Real.exp (Z+3) * ((s:ℝ)+1))
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [Real.exp_nat_mul]
  exact hc.trans (pow_le_pow_left₀ (by positivity) hs s)


theorem uniform_rate (R : ℕ) :
    ∃ S : ℕ, ∀ (Z : ℝ), 0 ≤ Z → ∀ k D : ℕ, k ≤ R → D ≤ ⌈2*Real.exp Z⌉₊ →
      (rate k D:ℝ) ≤ Real.exp ((S:ℝ)*(Z+3+S)) := by
  choose s hs using log_rate
  let S := (range (R+1)).sup s
  refine ⟨S,?_⟩
  intro Z hz k D hk hd
  have ht : s k ≤ S := Finset.le_sup (f:=s) (mem_range.mpr (by omega : k < R+1))
  have ht' : (s k:ℝ) ≤ S := by exact_mod_cast ht
  exact (hs k Z hz D hd).trans (Real.exp_le_exp.mpr
    (mul_le_mul ht' (show Z + 3 + (s k:ℝ) ≤ Z + 3 + S by linarith only [ht']) (by positivity) (by positivity)))


/-- Logarithmic size of the whole common-denominator step. The polynomial
is written uniformly over ℝ and ℕ[X]; no log of the H-dependent row
count is treated as a constant. -/
def ledger {α : Type*} [CommSemiring α] (R Z V : α) : α :=
  let T := (Z*2+1)*V
  let L := T+Z
  let X := Z+Z+Z+(Z+2)^8
  let M := T+(R+X)
  let P := ((Z+2)^8+2)^4 + (Z*2+Z) + L
  (P+2)^36 + M + P + L + Z

/-- The integer grid price l=qm, the common row error, the new grid and
the actual slow-factor constant are paid simultaneously. -/
def Paid (W B X : ℝ) (n d r k m q Q : ℕ) : Prop :=
  let l := q*m
  let P := ReciprocalSums.Diophantine.High.price B n d r l
  let M := (Q:ℝ)^(r*2+1)*(2^k*X)
  (l:ℝ) ≤ Real.exp W ∧ X ≤ Real.exp W ∧ M ≤ Real.exp W ∧ P ≤ W ∧
    (P+2)^36 ≤ W ∧
    Real.exp ((P+2)^18)*(M/(l:ℝ)) ≤ Real.exp W

theorem pay {R n d r k m q Q : ℕ} {Z V B X W : ℝ}
    (hz : 0 ≤ Z) (hv : 0 ≤ V) (hw : ledger (R:ℝ) Z V ≤ W)
    (hk : k ≤ R) (hn : (n:ℝ) ≤ Z) (hd : (d:ℝ) ≤ Z) (hr : r ≤ n)
    (hB : B ≤ Z) (hm : 0 < m) (hm' : (m:ℝ) ≤ Real.exp Z)
    (hq : 0 < q) (hq' : q ≤ Q^(r*2)) (hQ : (Q:ℝ) ≤ Real.exp V)
    (hx : 0 ≤ X) (hx' : X ≤ budget m n B (height B n)) :
    Paid W B X n d r k m q Q := by
  let T := (Z*2+1)*V
  let L := T+Z
  let G := Z+Z+Z+(Z+2)^8
  let E := T+((R:ℝ)+G)
  let U := ((Z+2)^8+2)^4 + (Z*2+Z) + L
  have ht : 0 ≤ T := by unfold T; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  have hg : 0 ≤ G := by unfold G; positivity
  have he : 0 ≤ E := by unfold E; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  change (U+2)^36 + E + U + L + Z ≤ W at hw
  have hU1 : (U+2)^36 + E + U + L ≤ W := (le_add_of_nonneg_right hz).trans hw
  have hU2 : (U+2)^36 + E + U ≤ W := (le_add_of_nonneg_right hl).trans hU1
  have hW : (U+2)^36 + E ≤ W := (le_add_of_nonneg_right hu).trans hU2
  have hr' : (r:ℝ) ≤ Z := (Nat.cast_le.mpr hr).trans hn
  have hQp (i : ℕ) (hi : i ≤ r*2+1) : (Q:ℝ)^i ≤ Real.exp T := by
    have hi' : (i:ℝ) ≤ Z*2+1 := by
      have h : (i:ℝ) ≤ (r:ℝ)*2+1 := by exact_mod_cast hi
      linarith only [hr',h]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ i).trans ?_
    rw [←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi' hv)
  have hqT : (q:ℝ) ≤ Real.exp T :=
    le_trans (by exact_mod_cast hq' : (q:ℝ) ≤ (Q:ℝ)^(r*2)) (hQp _ (by omega))
  have hL : ((q*m:ℕ):ℝ) ≤ Real.exp L := by
    rw [Nat.cast_mul,show L=T+Z from rfl, Real.exp_add]
    exact mul_le_mul hqT hm' (by positivity) (by positivity)
  have hmx : max B (n:ℝ) ≤ Z := max_le hB hn
  have hmx0 : 0 ≤ max B (n:ℝ) := (Nat.cast_nonneg n).trans (le_max_right _ _)
  have h8 := pow_le_pow_left₀ (by positivity : 0 ≤ max B (n:ℝ)+2)
    (add_le_add hmx (le_refl 2)) 8
  have hG : X ≤ Real.exp G := by
    have hn' : (n:ℝ) ≤ Real.exp Z := hn.trans (by linarith only [Real.add_one_le_exp Z])
    refine hx'.trans ?_
    unfold G budget height
    rw [Real.exp_add,Real.exp_add,Real.exp_add]
    exact mul_le_mul (mul_le_mul (mul_le_mul hm' hn' (by positivity) (by positivity))
      (Real.exp_le_exp.mpr hB) (by positivity) (by positivity))
      (Real.exp_le_exp.mpr h8) (by positivity) (by positivity)
  have h2 : (2:ℝ)^k ≤ Real.exp R := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    apply (pow_le_pow_left₀ (by norm_num) h k).trans
    rw [←Real.exp_nat_mul,mul_one]
    exact Real.exp_le_exp.mpr (Nat.cast_le.mpr hk)
  let M := (Q:ℝ)^(r*2+1)*(2^k*X)
  have hE : M ≤ Real.exp E := by
    unfold E M
    rw [Real.exp_add,Real.exp_add]
    exact mul_le_mul (hQp _ le_rfl) (mul_le_mul h2 hG hx (by positivity))
      (by positivity) (by positivity)
  let P := ReciprocalSums.Diophantine.High.price B n d r (q*m)
  have hp0 : 0 ≤ P := by
    exact le_trans (show 0 ≤ ReciprocalSums.Diophantine.High.sliceCost B n by unfold ReciprocalSums.Diophantine.High.sliceCost; positivity) (le_max_left _ _)
  have hp : P ≤ U := by
    have hp1 := pow_le_pow_left₀ (by positivity : 0 ≤ (max B (n:ℝ)+2)^8+2)
      (add_le_add h8 (le_refl 2)) 4
    have hp2 : ((r*2+d:ℕ):ℝ) ≤ Z*2+Z := by push_cast; linarith only [hr',hd]
    have hp3 : Real.log ((q*m:ℕ):ℝ) ≤ L := (Real.log_le_iff_le_exp (by positivity)).mpr hL
    unfold P ReciprocalSums.Diophantine.High.price ReciprocalSums.Diophantine.High.sliceCost U
    rw [max_le_iff,max_le_iff]
    have h4 : 0 ≤ ((Z+2)^8+2)^4 := by positivity
    have hd0 : 0 ≤ Z*2+Z := by positivity
    exact ⟨(hp1.trans (le_add_of_nonneg_right hd0)).trans (le_add_of_nonneg_right hl),
      (hp2.trans (le_add_of_nonneg_left h4)).trans (le_add_of_nonneg_right hl),
      hp3.trans (le_add_of_nonneg_left (add_nonneg h4 hd0))⟩
  have hp36 : (P+2)^36 ≤ (U+2)^36 := pow_le_pow_left₀ (by positivity)
    (add_le_add hp (le_refl 2)) _
  have hp18 : (P+2)^18 ≤ (U+2)^36 :=
    (pow_le_pow_right₀ (by linarith only [hp0] : 1 ≤ P+2) (by decide : 18 ≤ (36:ℕ))).trans hp36
  have hw0 : 0 ≤ (U+2)^36 := by positivity
  have hEW : E ≤ W := (le_add_of_nonneg_left hw0).trans hW
  have hgE : G ≤ E := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) R)).trans (le_add_of_nonneg_left ht)
  have hLW : L ≤ W := (le_add_of_nonneg_left (add_nonneg (add_nonneg hw0 he) hu)).trans hU1
  have hUW : U ≤ W := (le_add_of_nonneg_left (add_nonneg hw0 he)).trans hU2
  refine ⟨hL.trans (Real.exp_le_exp.mpr hLW),
    hG.trans (Real.exp_le_exp.mpr (hgE.trans hEW)), hE.trans (Real.exp_le_exp.mpr hEW),
    hp.trans hUW, hp36.trans ((le_add_of_nonneg_right he).trans hW),?_⟩
  have hM : 0 ≤ M := by unfold M; positivity
  have h1 : (1:ℝ) ≤ ((q*m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ q*m from Nat.mul_pos hq hm)
  have hME := (div_le_self hM h1).trans hE
  refine (mul_le_mul (Real.exp_le_exp.mpr hp18) hME (by positivity) (by positivity)).trans ?_
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr hW


def StepCost (R : ℕ) (Z W : ℝ) : Prop :=
  Z ≤ W ∧ ∀ {k D n d r m q : ℕ} {B X : ℝ},
    k ≤ R → D ≤ ⌈2*Real.exp Z⌉₊ → (n:ℝ) ≤ Z → (d:ℝ) ≤ Z → r ≤ n →
    B ≤ Z → 0 < m → (m:ℝ) ≤ Real.exp Z → 0 < q → q ≤ (rate k D)^(r*2) →
    0 ≤ X → X ≤ budget m n B (height B n) →
    Paid W B X n d r k m q (rate k D)

/-- One exponent covers every eligible k, same sample, and all rows.
W can be used as the next Z. In particular m does not have to be
bounded by exp B: exp Z suffices after an earlier correction. -/
theorem next_gate (R A c : ℕ) :
    ∃ t : ℕ, ∀ᶠ H : ℕ in atTop,
      StepCost R (envelope R A c H) (envelope R A t H) ∧
        Real.exp (envelope R A t H) ≤ Real.sqrt (ReciprocalSums.Analysis.InverseTheorem.R H) := by
  obtain ⟨S,hS⟩ := uniform_rate R
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C c)^c
  let P := ledger (Polynomial.C R) Y (Polynomial.C S * (Y+3+Polynomial.C S))
  obtain ⟨t,_,hp⟩ := exists_natPolynomial_eval_budget P
  refine ⟨t,?_⟩
  filter_upwards [scale_bounds R A t] with H hl
  refine ⟨?_,hl.2.2⟩
  let Z := envelope R A c H
  let W := envelope R A t H
  let V := (S:ℝ)*(Z+3+S)
  have hs : 0 ≤ testScale R A H := by linarith only [hl.1]
  have hz : 0 ≤ Z := by unfold Z envelope; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hw : ledger (R:ℝ) Z V ≤ W := by
    simpa [P,Y,ledger,Z,V,W,envelope,Polynomial.eval₂_pow] using hp (testScale R A H) hs
  constructor
  · apply le_trans _ hw
    unfold ledger
    dsimp only
    exact le_add_of_nonneg_left (by positivity)
  intro k D n d r m q B X hk hD hn hd hr hB hm hm' hq hq' hx hx'
  exact pay hz hv hw hk hn hd hr hB hm hm' hq hq' (hS Z hz k D hk hD) hx hx'


theorem Paid.mono {W W' B X : ℝ} {n d r k m q Q : ℕ}
    (h : Paid W B X n d r k m q Q) (hw : W ≤ W') : Paid W' B X n d r k m q Q := by
  obtain ⟨hl,hx,hm,hp,hp36,hslow⟩ := h
  have he := Real.exp_le_exp.mpr hw
  exact ⟨hl.trans he,hx.trans he,hm.trans he,hp.trans hw,hp36.trans hw,hslow.trans he⟩

theorem StepCost.mono {R : ℕ} {Z W W' : ℝ}
    (h : StepCost R Z W) (hw : W ≤ W') : StepCost R Z W' := by
  refine ⟨h.1.trans hw,?_⟩
  intro k D n d r m q B X hk hD hn hd hr hB hm hm' hq hq' hx hx'
  exact (h.2 hk hD hn hd hr hB hm hm' hq hq' hx hx').mono hw

def Stage (R C H : ℕ) (Z W : ℝ) : Prop :=
  ∃ T : ℝ, 0 ≤ Z ∧ Z ≤ T ∧ StepCost R Z T ∧ (Z+2)^5 ≤ T ∧ T ≤ W ∧
    2 * ((T + ReciprocalSums.Diophantine.High.liftCost T + 2) + (C:ℝ))^C ≤ W ∧
    Real.exp W ≤ Real.sqrt (ReciprocalSums.Analysis.InverseTheorem.R H) ∧
    ∀ {k D m n j : ℕ} {B Qrow : ℝ},
      1 ≤ k → k ≤ R → H.sqrt.sqrt+1 < 2^(j+1) → H.sqrt.sqrt < H/2^j →
      B ≤ Z → (n:ℝ) ≤ Z → (m:ℝ) ≤ Real.exp Z → 0 ≤ Qrow → Qrow ≤ height Z n →
      D ≤ ⌈2*Real.exp Z⌉₊ →
      let X := budget m n B Qrow
      X / (2:ℝ)^j < 1 ∧ rate k D ≤ H/2^j ∧
        (rate k D:ℝ)*(X/(2:ℝ)^(j*k)) ≤ 1

theorem stage (R A c C : ℕ) : ∃ t : ℕ, ∀ᶠ H : ℕ in atTop,
    Stage R C H (envelope R A c H) (envelope R A t H) := by
  obtain ⟨b,hb⟩ := next_gate R A c
  obtain ⟨u,hu⟩ := margin R A b 1
  obtain ⟨t,ht⟩ := margin R A u C
  refine ⟨t,?_⟩
  filter_upwards [scale_bounds R A c,hb,hu,ht,shell R A c] with H h0 h hT hW hs
  have hZ : 0 ≤ envelope R A c H := by
    have hh : 0 ≤ testScale R A H := le_trans (by norm_num) h0.1
    unfold envelope
    positivity
  have hpay := h.1.mono hT.2.1
  have hpre := (pow_le_pow_left₀ (by positivity : 0 ≤ envelope R A c H+2)
    (add_le_add h.1.1 (le_refl 2)) 5).trans hT.2.2.1
  exact ⟨envelope R A u H,hZ,hpay.1,hpay,hpre,hW.2.1,hW.2.2.2.1,hW.2.2.2.2,hs⟩


theorem schedule (R A c C N : ℕ) :
    ∃ u : ℕ → ℕ, u 0 = c ∧ ∀ᶠ H : ℕ in atTop,
      ∀ i < N, Stage R C H (envelope R A (u i) H) (envelope R A (u (i+1)) H) := by
  choose f hf using fun b => stage R A b C
  let u := fun i : ℕ => Nat.rec (motive:=fun _ => ℕ) c (fun _ z => f z) i
  refine ⟨u,rfl,?_⟩
  have h : ∀ᶠ H : ℕ in atTop, ∀ i ∈ range N,
      Stage R C H (envelope R A (u i) H) (envelope R A (u (i+1)) H) :=
    (eventually_all_finset _).mpr (fun i _ => hf (u i))
  filter_upwards [h] with H hh
  exact fun i hi => hh i (mem_range.mpr hi)

end ReciprocalSums.LocalEstimates
end
