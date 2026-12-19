import ReciprocalSums.SimultaneousPrimes.CrossDensity
import ReciprocalSums.SimultaneousPrimes.CrossFees

/-! Exact transfer from an intersection of six-line failures to the
primitive ideal classes indexed by its CRT tuples, on one generator list. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.CrossSieve
open ReciprocalSums.PrimesInNumberFields (gen_prod phiE primitive)
open G5.RootSubsetMoment ReciprocalSums.Transference ReciprocalSums.Count
noncomputable section
namespace ReciprocalSums.CrossKai.NormPlane
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}
variable {D : Frame 6} {N : NormPlane D.forms e}
variable {x y a b : ℤ} {T : Finset ℕ} {p : ℕ}

structure Ready (D : Frame 6) (N : NormPlane D.forms e) : Prop extends Fixed D N where
  costs : ∀ i : Fin 6, G D (some i) ∣ D.modulus
  large : ∀ p : ℕ, p.Prime → p ∉ D.S → 64 ≤ p ∧ ReciprocalSums.CrossPeak.cut D.forms < p

def ledger (N : NormPlane D.forms e) (T : Finset ℕ) (α : 𝓞 E)
    (i : T) : ZMod i.val × ZMod i.val :=
  (((dot N.left (coord e α) / N.index : ℤ):ZMod i.val),
   ((dot N.right (coord e α) / N.index : ℤ):ZMod i.val))

theorem ledger_at (N : NormPlane D.forms e) (T : Finset ℕ) (x y : ℤ) (i : T) :
    N.ledger T (N.point x y) i = ((x:ZMod i.val),(y:ZMod i.val)) := by
  have hi : (N.index:ℤ) ≠ 0 := by exact_mod_cast N.index_pos.ne'
  rw [ledger,N.x_read,N.y_read,Int.mul_ediv_cancel_left _ hi,Int.mul_ediv_cancel_left _ hi]

theorem Fixed.ledger_eq (h : Fixed D N)
    (hp : ∀ p∈T, p.Prime) (hu : ∀ p∈T, p ∉ D.S)
    (x y a b : ℤ) :
    N.ledger T (N.point x y) = N.ledger T (N.point a b) ↔
      N.point x y - N.point a b ∈ gen (↑(∏ p ∈ T,p):𝓞 E) := by
  have hc : (∏ p ∈ T,p).Coprime N.index :=
    Nat.coprime_prod_left_iff.mpr fun p hq =>
      Nat.Coprime.of_dvd_right h.idx (h.outside (hp p hq) (hu p hq))
  have hall (r : ℤ) : ((↑(∏ p ∈ T,p):ℤ) ∣ r) ↔ ∀ i : T, (i.val:ℤ) ∣ r := by
    rw [Nat.cast_prod]
    constructor
    · intro hd i
      exact (dvd_prod_of_mem (fun p : ℕ => (p:ℤ)) i.property).trans hd
    · intro hd
      apply prod_dvd_of_coprime
      · intro p hq r hr hn
        exact ((Nat.coprime_primes (hp p hq) (hp r hr)).mpr hn).isCoprime
      · exact fun p hq => hd ⟨p,hq⟩
  constructor
  · intro he
    have hm (i : T) := congrFun he i
    simp only [ledger_at,Prod.mk.injEq,zmod_iff] at hm
    exact N.point_congr ((hall _).mpr fun i => (hm i).1) ((hall _).mpr fun i => (hm i).2)
  · intro he
    obtain ⟨hx,hy⟩ := N.congr_of_point he hc
    funext i
    rw [ledger_at,ledger_at,Prod.mk.injEq,zmod_iff,zmod_iff]
    exact ⟨(hall _).mp hx i,(hall _).mp hy i⟩

theorem Ready.fee_test (h : Ready D N)
    (hx : InClass D x y) (hy : ∀ i, 0 < V D.forms x y (some i))
    (hp : p.Prime) (hu : p ∉ D.S) (i : Fin 6) :
    p ∣ valAt e N.rows (N.fees D) (N.point x y) i ↔
      V D.forms (x:ZMod p) (y:ZMod p) (some i) = 0 := by
  obtain ⟨q,-,hv,he⟩ := N.quoted h.good hx (Z:=0)
    (fun i => by simpa using hy i) i
  have hh := Nat.Coprime.of_dvd_right (h.costs i) (h.toFixed.outside hp hu)
  rw [valAt,he,Int.toNat_natCast,Nat.mul_div_cancel_left _ (N.fees_pos h.good i),
      value_iff,hv,← Nat.cast_mul,Int.natCast_dvd_natCast]
  exact ⟨fun hd => dvd_mul_of_dvd_right hd _,
    fun hd => (hp.dvd_mul.mp hd).resolve_left (hp.coprime_iff_not_dvd.mp hh)⟩

theorem Ready.old_units (h : Ready D N) (hx : InClass D x y)
    (hy : ∀ i, 0 < V D.forms x y (some i)) (hp : p ∈ D.S) (i : Fin 6) :
    ¬ p ∣ valAt e N.rows (N.fees D) (N.point x y) i := by
  obtain ⟨q,-,hv,he⟩ := N.quoted h.good hx (Z:=0)
    (fun i => by simpa using hy i) i
  rw [valAt,he,Int.toNat_natCast,Nat.mul_div_cancel_left _ (N.fees_pos h.good i)]
  obtain ⟨v,hv',hu⟩ := h.good.split_value hx (some i)
  have hg : (G D (some i):ℤ) ≠ 0 := by exact_mod_cast (h.good.G_pos _).ne'
  have hq : v = (q:ℤ) := mul_left_cancel₀ hg (hv'.symm.trans hv)
  rw [hq,Int.natAbs_natCast] at hu
  have hp' := (h.good.support p).mp hp
  exact hp'.1.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hp'.2 hu)

theorem Fixed.nonzero_quad (h : Fixed D N) (hE : Module.finrank ℚ E = 2)
    {I : Ideal (𝓞 E)} (hI : Prime I) (hgen : gen (N.point x y) = N.oldIdeal D*I)
    (hp : p.Prime) (hu : p ∉ D.S) (hs : p^2 < Ideal.absNorm I) :
    V D.forms (x:ZMod p) (y:ZMod p) none ≠ 0 := by
  have hc := Nat.Coprime.of_dvd_right h.nbr (h.outside hp hu)
  intro hz
  have hd : p ∣ Ideal.absNorm (gen (N.point x y)) := by
    rw [N.ideal_norm]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp ((value_iff _ _ _ _ _).mp hz)) _
  rw [hgen,map_mul,h.old_norm hE] at hd
  exact ReciprocalSums.PrimesInNumberFields.fresh_norm hE hI hp hs
    ((hp.dvd_mul.mp hd).resolve_left (hp.coprime_iff_not_dvd.mp hc))

theorem Fixed.one_tuple (h : Fixed D N) (hE : Module.finrank ℚ E = 2)
    (U : Finset (Ideal (𝓞 E) × 𝓞 E))
    (T : Finset ℕ) (hp : ∀ p∈T, p.Prime) (hu : ∀ p∈T, p ∉ D.S)
    (v : ∀ i:T, ZMod i.val × ZMod i.val)
    (hv : ∀ i:T, V D.forms (v i).1 (v i).2 none ≠ 0) :
    ∃ ζ : 𝓞 E, primitive (N.oldIdeal D) (N.stepSize D*(∏ p∈T,p)) ζ ∧
      ((U.filter fun z => z.2 - N.origin D ∈ N.fixedCell D).filter
        fun z => N.ledger T z.2 = v) =
      U.filter (fun z => z.2 - ζ ∈ N.reserve D (∏ p∈T,p)) := by
  obtain ⟨j,k,hjk,hm,hz⟩ := h.lift_tuple hE T hp hu v hv
  have hc : D.modulus.Coprime (∏ p∈T,p) := Nat.coprime_prod_right_iff.mpr
    (fun p hq => (h.outside (hp p hq) (hu p hq)).symm)
  have he : N.ledger T (N.point j k) = v := by
    funext i
    rw [ledger_at]
    exact Prod.ext (hjk i).1 (hjk i).2
  refine ⟨N.point j k,hz,?_⟩
  ext1 z
  rw [mem_filter,mem_filter,mem_filter,h.split hc hm,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hx
  obtain ⟨x,y,hxy,-⟩ := h.lifted hx
  rw [hxy,← he,h.ledger_eq hp hu]

theorem Ready.subset_estimate (h : Ready D N) (hE : Module.finrank ℚ E = 2)
    (U : Finset (Ideal (𝓞 E) × 𝓞 E))
    (T : Finset ℕ) (hp : ∀ p∈T, p.Prime) (hu : ∀ p∈T, p ∉ D.S)
    (hU : ∀ z ∈ U, z.2 - N.origin D ∈ N.fixedCell D →
      Prime z.1 ∧ gen z.2 = N.oldIdeal D*z.1 ∧
      (∀ p ∈ T, p^2 < Ideal.absNorm z.1) ∧
      ∀ x y, z.2 = N.point x y → ∀ i, 0 < V D.forms x y (some i))
    {A ψ : ℝ} (hψ : 0 ≤ ψ)
    (hK : ∀ ζ : 𝓞 E, primitive (N.oldIdeal D) (N.stepSize D*(∏ p∈T,p)) ζ →
      |(∑ z ∈ U with z.2 - ζ ∈ N.reserve D (∏ p∈T,p), lnWt z) -
        A/(phiE E (N.stepSize D*(∏ p∈T,p)):ℝ)| ≤ ψ) :
    |subsetMoment (U.filter fun z => z.2 - N.origin D ∈ N.fixedCell D)
        lnWt (hit e N.rows (N.fees D)) T -
        (A/(phiE E (N.stepSize D):ℝ))*(∏ p∈T, fraction E p)| ≤
      ((∏ p∈T,p):ℝ)^2 * ψ := by
  letI : ∀ i:T, Fact i.val.Prime := fun i => ⟨hp _ i.property⟩
  let S (i : T) := univ.filter (fun z : ZMod i.val × ZMod i.val =>
    V D.forms z.1 z.2 none ≠ 0 ∧ ∃ j : Fin 6, V D.forms z.1 z.2 (some j) = 0)
  let B := Fintype.piFinset S
  let Ω := (U.filter fun z => z.2 - N.origin D ∈ N.fixedCell D)
  let f (z : Ideal (𝓞 E) × 𝓞 E) := N.ledger T z.2
  have ht (z : Ideal (𝓞 E) × 𝓞 E) (hz : z∈Ω) :
      (∀ p∈T, hit e N.rows (N.fees D) p z) ↔ f z ∈ B := by
    obtain ⟨hm,hξ⟩ := mem_filter.mp hz
    obtain ⟨hI,hg,hs,hl⟩ := hU z hm hξ
    obtain ⟨x,y,hxy,hc⟩ := h.toFixed.lifted hξ
    have he (p : ℕ) (ht' : p ∈ T) := h.fee_test hc (hl x y hxy) (hp p ht') (hu p ht')
    rw [hxy] at hg
    rw [Fintype.mem_piFinset]
    constructor
    · intro ha i
      obtain ⟨j,hj⟩ := ha i.val i.property
      rw [hxy] at hj
      unfold S f
      rw [hxy,ledger_at,mem_filter]
      exact ⟨mem_univ _,h.toFixed.nonzero_quad hE hI hg (hp _ i.property)
        (hu _ i.property) (hs _ i.property),j,(he _ i.property j).mp hj⟩
    · intro ha p ht'
      let i : T := ⟨p,ht'⟩
      have hh := ha i
      unfold S f at hh
      rw [hxy,ledger_at,mem_filter] at hh
      obtain ⟨j,hj⟩ := hh.2.2
      refine ⟨j,?_⟩
      rw [hxy]
      exact (he p ht' j).mpr hj
  have hsize : B.card ≤ (∏ p∈T,p)^2 := by
    rw [show B = Fintype.piFinset S from rfl,Fintype.card_piFinset,← Finset.prod_coe_sort T (fun p : ℕ => p),
      ← Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro i _
    simpa only [Fintype.card_prod,ZMod.card,pow_two,id_eq] using Finset.card_le_univ (S i)
  have hcard : B.card = ∏ p∈T, 6*(p-1) := by
    rw [show B = Fintype.piFinset S from rfl,Fintype.card_piFinset,← Finset.prod_coe_sort T (fun p => 6*(p-1))]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hc := ReciprocalSums.CrossPeak.line_card
      D.forms h.good.regular (h.large i.val (hp _ i.property) (hu _ i.property)).2
    refine Eq.trans ?_ hc
    apply congrArg Finset.card
    apply Finset.ext
    intro z
    simp only [S, Finset.mem_filter]
  let d := ∏ p∈T,p
  have hb (v) (hv : v ∈ B) :
      |(∑ z ∈ Ω with f z = v, lnWt z) - A/(phiE E (N.stepSize D*d):ℝ)| ≤ ψ := by
    have hu' (i : T) := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hv i)).2.1
    obtain ⟨ζ,hζ,he⟩ := h.toFixed.one_tuple hE U T hp hu v hu'
    unfold Ω f
    rw [he]
    exact hK ζ hζ
  have hc : A * ((B.card:ℝ) / (phiE E (N.stepSize D*d):ℝ)) =
      (A / (phiE E (N.stepSize D):ℝ)) * (∏ p∈T,fraction E p) := by
    unfold d fraction
    rw [hcard,h.toFixed.phi_factor T hp hu,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod,
      prod_div_distrib]
    ring
  unfold subsetMoment
  rw [ReciprocalSums.PrimesInNumberFields.event_by_fibres Ω B f lnWt (fun z => ∀ p∈T, hit e N.rows (N.fees D) p z) ht,
    ← hc]
  refine (ReciprocalSums.PrimesInNumberFields.summed_residual B (fun v => ∑ z ∈ Ω with f z = v, lnWt z)
    A _ ψ hb).trans (mul_le_mul_of_nonneg_right ?_ hψ)
  simpa only [Nat.cast_pow,Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr hsize

end ReciprocalSums.CrossKai.NormPlane
