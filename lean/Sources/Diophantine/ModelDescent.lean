import DotsModelProject

/-! Red49. Descent of a meromorphic quotient on the actual two-j chart.
Do not require a fixed degree or independence of its monomials. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace DotsMod
open Filter UpperHalfPlane
open scoped Topology Classical

variable {ι : Type*}

theorem RJet.prod (s : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i, RJet (f i)) :
    RJet (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact RJet.one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem common_germs (s : Finset ι) (G : ι → ℍ → ℂ) (hG : ∀ i, RationalGerm (G i)) :
    ∃ (D : ℂ → ℂ) (w : ι → ℂ → ℂ), (∀ i ∈ s, RJet (w i)) ∧
      ∀ᶠ z in atImInfty, D (qq z) ≠ 0 ∧
        ∀ i ∈ s, w i (qq z) = D (qq z) * G i z := by
  unfold RationalGerm at hG
  choose a b hb using hG
  refine ⟨fun t => ∏ i ∈ s, b i t,fun i t => a i t * ∏ j ∈ s.erase i, b j t,
    fun i _ => (hb i).1.mul (RJet.prod _ b fun j => (hb j).2.1),?_⟩
  have he : ∀ᶠ z in atImInfty,
      ∀ i ∈ s, b i (qq z) ≠ 0 ∧ a i (qq z) = b i (qq z) * G i z :=
    (eventually_all_finset s).mpr fun i _ => (hb i).2.2
  filter_upwards [he] with z hz
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i hi => (hz i hi).1,fun i hi => ?_⟩
  rw [(hz i hi).2,← Finset.mul_prod_erase s (fun j => b j (qq z)) hi]
  ring

def form (s : Finset ι) (c : ι → ℂ) (G : ι → ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ i ∈ s, c i * G i z

theorem read_comb {s : Finset ι} {w : ι → ℂ → ℂ} {G : ι → ℍ → ℂ}
    {z : ℍ} {d : ℂ} (h : ∀ i ∈ s, w i (qq z) = d * G i z) (c : ι → ℂ) :
    comb s c w (qq z) = d * form s c G z := by
  unfold comb form
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]; ring

theorem read_scaled {s : Finset ι} {w : ι → ℂ → ℂ} {G : ι → ℍ → ℂ}
    {z : ℍ} {d : ℂ} (h : ∀ i ∈ s, w i (qq z) = d * G i z) (c : ι → ℂ)
    (a : ℂ → ℂ) :
    comb s c (fun i t => a t * w i t) (qq z) = d * (a (qq z) * form s c G z) := by
  unfold comb form
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  change c i * (a (qq z) * w i (qq z)) = _
  rw [h i hi]
  ring

theorem descend_forms (s : Finset ι) (G : ι → ℍ → ℂ) (hG : ∀ i, RationalGerm (G i))
    {F : ℍ → ℂ} (hF : RationalGerm F) (p q : ι → ℂ)
    (he : ∀ᶠ z in atImInfty, form s q G z ≠ 0 ∧ form s p G z = form s q G z * F z) :
    ∃ P Q : ι → ℤ, ∀ᶠ z in atImInfty, form s (fun i => (Q i:ℂ)) G z ≠ 0 ∧
      form s (fun i => (P i:ℂ)) G z = form s (fun i => (Q i:ℂ)) G z * F z := by
  obtain ⟨D,w,hw,ht⟩ := common_germs s G hG
  obtain ⟨a,b,ha,hb,hf⟩ := hF
  have h₁ : ∀ᶠ z in atImInfty, comb s p (fun i t => b t * w i t) (qq z) =
      comb s q (fun i t => a t * w i t) (qq z) := by
    filter_upwards [ht,hf,he] with z hz hfz hez
    rw [read_scaled hz.2,read_scaled hz.2,hfz.2,hez.2]
    ring
  have h₂ : ∀ᶠ z in atImInfty, comb s q w (qq z) ≠ 0 := by
    filter_upwards [ht,he] with z hz hez
    rw [read_comb hz.2]
    exact mul_ne_zero hz.1 hez.1
  obtain ⟨P,Q,hPQ⟩ := project_jet (s:=s) (u:=fun i t => b t * w i t)
    (v:=fun i t => a t * w i t) (w:=w) p q (fun i hi => hb.mul (hw i hi))
    (fun i hi => ha.mul (hw i hi)) hw h₁ h₂
  refine ⟨P,Q,?_⟩
  filter_upwards [hPQ,ht,hf] with z h hz hfz
  rw [read_comb hz.2,read_scaled hz.2,read_scaled hz.2,hfz.2] at h
  refine ⟨right_ne_zero_of_mul h.1, mul_left_cancel₀ hfz.1 ?_⟩
  rw [mul_left_cancel₀ hz.1 h.2]
  ring

abbrev Exp2 := Fin 2 →₀ ℕ

def mon (b : ℍ → ℂ) (i : Exp2) (z : ℍ) : ℂ :=
  i.prod fun j n => (![jv z,b z] j) ^ n

def iev (b : ℍ → ℂ) (z : ℍ) := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![jv z,b z]

theorem mon_rat {b : ℍ → ℂ} (hb : RationalGerm b) (i : Exp2) :
    RationalGerm (mon b i) := by
  have hj (j : Fin 2) : RationalGerm (fun z => ![jv z,b z] j) := by
    fin_cases j
    · exact rational_jv
    · exact hb
  exact RationalGerm.prod i.support (fun j z => ![jv z,b z] j ^ i j)
    (fun j _ => (hj j).pow (i j))

theorem read_ev (b : ℍ → ℂ) (z : ℍ) {s : Finset Exp2} {p : Pair ℂ}
    (hp : p.support ⊆ s) : ev b z p = form s p.coeff (mon b) z := by
  have he := congrArg (ev b z) (MvPolynomial.as_sum p)
  simp only [map_sum,ev,MvPolynomial.eval_monomial] at he
  refine he.trans (Finset.sum_subset hp ?_)
  intro i _ h
  rw [MvPolynomial.notMem_support_iff.mp h,zero_mul]

def make (s : Finset Exp2) (p : Exp2 → ℤ) : Pair ℤ :=
  ∑ i ∈ s, MvPolynomial.monomial i (p i)

theorem read_iev (b : ℍ → ℂ) (z : ℍ) (s : Finset Exp2) (p : Exp2 → ℤ) :
    iev b z (make s p) = form s (fun i => (p i:ℂ)) (mon b) z := by
  simp only [make,iev,map_sum,MvPolynomial.eval₂Hom_monomial]
  rfl

theorem integer_rep {b F : ℍ → ℂ} (hb : RationalGerm b)
    (hf : RationalGerm F) (hr : Rep b F) :
    ∃ p q : Pair ℤ, ∀ᶠ z in atImInfty, iev b z q ≠ 0 ∧ iev b z p = iev b z q * F z := by
  obtain ⟨p,q,h⟩ := hr
  let s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  have he : ∀ᶠ z in atImInfty, form s q.coeff (mon b) z ≠ 0 ∧
      form s p.coeff (mon b) z = form s q.coeff (mon b) z * F z := by
    filter_upwards [h] with z hz
    rwa [read_ev b z hp,read_ev b z hq] at hz
  obtain ⟨P,Q,hPQ⟩ := descend_forms s (mon b) (mon_rat hb) hf p.coeff q.coeff he
  refine ⟨make s P,make s Q,?_⟩
  simpa only [read_iev] using hPQ

end DotsMod
#print axioms DotsMod.descend_forms
#print axioms DotsMod.integer_rep
