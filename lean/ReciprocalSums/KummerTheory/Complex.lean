import ReciprocalSums.KummerTheory.Surjective
import ReciprocalSums.Descent.ComplexMultiplication.CMChart

/-! Every complex Legendre parameter is realized by an actual ordered
pair of half-periods on a lattice. We use a polynomial identity, not a
generic six-distinct-roots assertion: the elliptic fixed points count too. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open UpperHalfPlane PeriodPair

private def Labels (L : PeriodPair) (x : ℂ) : Prop :=
  ∃ a b : ℂ, WP.Mark L a b ∧ WP.lam L a b = x

private theorem labels_sub {L : PeriodPair} {x : ℂ} (h : Labels L x) : Labels L (1-x) := by
  obtain ⟨a,b,m,rfl⟩ := h
  have m' : WP.Mark L b a := ⟨m.nb,m.tb,m.na,m.ta,
    fun hh => m.sep (by simpa only [neg_sub] using neg_mem hh)⟩
  refine ⟨b,a,m',?_⟩
  rw [m'.lam_x,m.lam_x,add_comm b a,WP.x,WP.x]
  have h₁ := sub_ne_zero.mpr m.ba
  have h₂ := sub_ne_zero.mpr m'.ba
  field_simp
  ring

private theorem labels_inv {L : PeriodPair} {x : ℂ} (h : Labels L x) : Labels L x⁻¹ := by
  obtain ⟨a,b,m,rfl⟩ := h
  have m' : WP.Mark L a (a+b) := ⟨m.na,m.ta,m.nc,m.tc,by simpa using m.nb⟩
  have hp : ℘[L] (a+(a+b)) = ℘[L] b := WP.eq_of_period L (by
    rw [show a+(a+b)-b=a+a by ring]
    exact m.ta)
  refine ⟨a,a+b,m',?_⟩
  rw [m'.lam_x,m.lam_x,WP.x,WP.x,hp,inv_div]

private def legJ (x : ℂ) := (16*(1-x+x^2))^3 / (16*x^2*(1-x)^2)

private lemma read_pair {L : PeriodPair} {x y : ℂ} (h : Labels L x) (hx : x ≠ 0)
    (he : (x*y-1)*(x*(1-y)-1) = 0) : Labels L y := by
  have hu {w : ℂ} (e : x*w-1=0) : w=x⁻¹ :=
    ((eq_div_iff hx).mpr ((mul_comm w x).trans (sub_eq_zero.mp e))).trans (one_div x)
  rcases mul_eq_zero.mp he with e|e
  · rw [hu e]
    exact labels_inv h
  · have es : y=1-x⁻¹ := by rw [←hu e,sub_sub_cancel]
    rw [es]
    exact labels_sub (labels_inv h)

private theorem read_legJ {L : PeriodPair} {a b y : ℂ}
    (m : WP.Mark L a b) (hy : y ≠ 0) (hy' : y ≠ 1)
    (he : legJ (WP.lam L a b) = legJ y) : Labels L y := by
  let x := WP.lam L a b
  have nx : x ≠ 0 := m.nz
  have n1 : 1-x ≠ 0 := sub_ne_zero.mpr m.no.symm
  have n2 : 1-y ≠ 0 := sub_ne_zero.mpr hy'.symm
  have dx : 16*x^2*(1-x)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nx)) (pow_ne_zero _ n1)
  have dy : 16*y^2*(1-y)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) (pow_ne_zero _ n2)
  change legJ x = legJ y at he
  unfold legJ at he
  have eq := (div_eq_div_iff dx dy).mp he
  have fac : ((y-x)*(y-(1-x))) * (((x*y-1)*(x*(1-y)-1)) *
      (((1-x)*y-1)*((1-x)*(1-y)-1))) = 0 := by
    linear_combination -(1/65536 : ℂ) * eq
  have hx : Labels L x := ⟨a,b,m,rfl⟩
  rcases mul_eq_zero.mp fac with e|e
  · rcases mul_eq_zero.mp e with e|e
    · rw [sub_eq_zero.mp e]; exact hx
    · rw [sub_eq_zero.mp e]; exact labels_sub hx
  · rcases mul_eq_zero.mp e with e|e
    · exact read_pair hx nx e
    · exact read_pair (labels_sub hx) n1 e

private def jPeriods (z : ℍ) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero,?_⟩
    intro r
    change r • (1:ℂ) ≠ (z:ℂ)
    rw [Complex.real_smul,mul_one]
    intro e
    exact z.im_pos.ne ((Complex.ofReal_im r).symm.trans (congrArg Complex.im e))

private def period_chart (z : ℍ) : Chart (jPeriods z).lattice.toAddSubgroup where
  w := 1
  z := z
  nw := one_ne_zero
  mem t := by
    change t ∈ (jPeriods z).lattice ↔ ∃ a b : ℤ, t = (1:ℂ) * (a*(z:ℂ)+b)
    rw [PeriodPair.mem_lattice]
    simp only [jPeriods,mul_one,one_mul]
    exact exists_congr fun _ => exists_congr fun _ => eq_comm

theorem complex_target (F : ℂ) (hf : F ≠ 0) (hl : F ≠ 1) :
    ∃ (L : PeriodPair) (a b : ℂ), WP.Mark L a b ∧ WP.lam L a b = F := by
  obtain ⟨z,hz⟩ := j_surjective (legJ F)
  let L := jPeriods z
  let C : Chart L.lattice.toAddSubgroup := period_chart z
  have hd : Delta L.lattice.toAddSubgroup ≠ 0 := by
    rw [Delta_chart C]
    exact C.value_ne
  refine ⟨L,read_legJ (WP.standard L) hf hl ?_⟩
  have eq := congrArg (fun v : ℂ => v⁻¹) ((Return.presented (WP.standard L) hd).symm.trans
    (Return.chart C))
  simp only [inv_div] at eq
  exact eq.trans hz

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
