import DotsCTQuote
import DotsCTPeriod
import ReceiverSplitCompress

/-!
# A single local clock at each fixed tame height

A locally constant character trivial on inertia is determined by its
value on this one Frobenius. Compactness is only used in the finite
target, not on any space of unlabelled cocycles.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver Filter
open AstraSelmer CM.AxisPair CM.AxisPair.Solving
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
variable {B D:Type} [AddCommGroup B] [AddCommGroup D]
variable {g:G} {ι:Type} {V:Ultrafilter ι}

theorem pin_clock (hg:cyclo 2 g) {t s:G→*Multiplicative B}
    (ht:IsLocallyConstant t) (hs:IsLocallyConstant s)
    (hit:∀σ∈inertia,t σ=1) (his:∀σ∈inertia,s σ=1) (he:t g=s g) :
    t=s := by
  have hc:IsClosed ((t.eqLocus s):Set G):=by
    rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro σ hσ
    have ht':∀ᶠ τ in 𝓝 σ,t τ=t σ := (ht.isOpen_fiber (t σ)).mem_nhds rfl
    have hs':∀ᶠ τ in 𝓝 σ,s τ=s σ := (hs.isOpen_fiber (s σ)).mem_nhds rfl
    filter_upwards [ht',hs'] with τ ht₁ hs₁
    intro h
    exact hσ (ht₁.symm.trans ((show t τ=s τ from h).trans hs₁))
  have hi:inertia≤t.eqLocus s := fun σ hσ=>(hit σ hσ).trans (his σ hσ).symm
  exact MonoidHom.ext fun σ=>generate hg (t.eqLocus s) hc he hi σ

theorem clock_limit [Finite B] (hg:cyclo 2 g) (t:ι→G→*Multiplicative B)
    (ht:∀ᶠ i in V,IsLocallyConstant (t i) ∧ ∀σ∈inertia,t i σ=1) :
    ∃s:G→*Multiplicative B,IsLocallyConstant s ∧ (∀σ∈inertia,s σ=1) ∧
      ∀ᶠ i in V,t i=s := by
  obtain ⟨d,hd⟩:∃d:Multiplicative B,∀ᶠ i in V,t i g=d:=
    (Ultrafilter.eventually_exists_iff (f:=V) (P:=fun d i=>t i g=d)).mp
      (Eventually.of_forall fun _=>⟨_,rfl⟩)
  obtain ⟨j,hj,he⟩:=(ht.and hd).exists
  refine ⟨t j,hj.1,hj.2,?_⟩
  filter_upwards [ht,hd] with i hi h
  exact pin_clock hg hi.1 hj.1 hi.2 hj.2 (h.trans he.symm)

open DotsCT.Ink PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
local notation "O" => ℤ_[2]

theorem project_const (p:B→+D) {t:G→*Multiplicative B}
    (h:IsLocallyConstant t) : IsLocallyConstant (project p t) :=
  h.comp (fun x=>Multiplicative.ofAdd (p x.toAdd))

theorem project_inert (p:B→+D) {t:G→*Multiplicative B}
    (h:∀σ∈inertia,t σ=1) : ∀σ∈inertia,project p t σ=1 := by
  intro σ hσ
  change Multiplicative.ofAdd (p (t σ).toAdd)=1
  simp [h σ hσ]

theorem push_cast {b h:ℕ} (hb:b≤h) (f:I h→O) (i:I b) :
    (push b f i:k)=Tr (shrink hb) k (fun j=>(f j:k)) i := by
  rw [push,dite_eq_left hb]
  change _=Integral.pile (shrink hb) (fun j=>(f j:k)) i
  rw [fold,PadicInt.coe_sum,Integral.pile]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he:shrink hb j=i
  · have hf:ZMod.castHom (pow_dvd_pow 2 hb) (I b) j=i:=he
    conv_lhs => rw [ite_eq_left hf]
    exact (ite_eq_left he).symm
  · have hf:ZMod.castHom (pow_dvd_pow 2 hb) (I b) j≠i:=he
    conv_lhs => rw [ite_eq_right hf]
    exact PadicInt.coe_zero.trans (ite_eq_right he).symm

theorem push_small {b h:ℕ} (hb:b≤h) (f:I h→O) (hs:∀j,‖f j‖≤1/2) (i:I b) :
    ‖push b f i‖≤1/2 := by
  rw [←CM.Tate.incl_norm,push,dite_eq_left hb,fold,map_sum]
  have aux (S:Finset (I h)) :
      ‖∑j∈S,CM.Tate.incl (if shrink hb j=i then f j else 0)‖≤1/2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      refine CM.Tate.add_norm_le ?_ ih
      rw [CM.Tate.incl_norm]
      split
      · exact hs j
      · simp
  exact aux Finset.univ

theorem project_clock {n:ι→ℕ} (hg:cyclo 2 g)
    (t:∀i,G→*Multiplicative (I (n i))) (hn:Tendsto n V atTop)
    (ht:∀ᶠ i in V,IsLocallyConstant (t i) ∧ ∀σ∈inertia,t i σ=1)
    (b:ℕ) : ∃s:G→*Multiplicative (I b),IsLocallyConstant s ∧ (∀σ∈inertia,s σ=1) ∧
      ∀ᶠ i in V,∃h:b≤n i,project (shrink h) (t i)=s := by
  let p:∀i,I (n i)→+I b:=fun i=>if h:b≤n i then shrink h else 0
  obtain ⟨s,hs,hi,he⟩:=clock_limit (V:=V) hg (fun i=>project (p i) (t i))
    (ht.mono fun i h=>⟨project_const _ h.1,project_inert _ h.2⟩)
  refine ⟨s,hs,hi,?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop b),he] with i hi hx
  exact ⟨hi,by simpa only [p,dite_eq_left hi] using hx⟩

theorem receipt {m ε:ℚ} {K:ℕ} (s:Sample K ε m)
    (hg:cyclo 2 g) {v:ℕ→L} (hv:Compatible g v)
    {Z:Points (m:C)→+C} (hZ:NormalLog (m:=m) Z)
    {n:ι→ℕ} (hn:Tendsto n V atTop)
    (t:∀i,G→*Multiplicative (I (n i)))
    (Y:∀i,I (n i)→Geom (m:k)) (c:∀i,I (n i)→O)
    (ht:∀ᶠ i in V,IsLocallyConstant (t i) ∧ ∀σ∈inertia,t i σ=1)
    (he:∀ᶠ i in V,Shift (t i) (Y i) ∧ (∀j,‖c i j‖≤1/2) ∧
      Billed (m:=m) g (v (n i)) (n i) (t i) Z (Y i) (fun j=>(c i j:k)))
    {f:Tape} (hf:Tendsto (fun i=>stamp (c i)) V (𝓝 f)) (b:ℕ) :
    ∃(p:G→*Multiplicative (I b)) (u:I b→O) (P:I b→Geom (m:k)),
      IsLocallyConstant p ∧ (∀σ∈inertia,p σ=1) ∧
      Tendsto (fun i=>push b (c i)) V (𝓝 u) ∧ wrap b ∣ f-stamp u ∧
      Shift p P ∧ (∀j,thin m (P j)) ∧
      Encodes (m:=m) g (v b) b p Z P (fun j=>(u j:k)) ∧
      ∀a:ℕ,∀ᶠ i in V,∃h:b≤n i,project (shrink h) (t i)=p ∧
        LocalDiff a (charge (Tr (shrink h) ℤ (table (t i g).toAdd))
          (Tr (shrink h) _ (Y i))) P (fun σ=>shrink h (t i σ).toAdd) := by
  obtain ⟨u,hu,hd,-⟩:=fixed_period hn c hf b
  obtain ⟨p,hp,hi,hh⟩:=project_clock hg t hn ht b
  have hs (j:I b) : ‖(u j:k)‖≤1/2 := by
    rw [PadicInt.norm_coe]
    apply le_of_tendsto (tendsto_pi_nhds.mp hu j).norm
    filter_upwards [he,hn.eventually (eventually_ge_atTop b)] with i hi hb
    exact push_small hb (c i) hi.2.1 j
  have hz (j:I b) : (2:ℕ)^b•j=0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨P,⟨hp₁,hp₂,hp₃⟩,-⟩:=encode s hg b (hv.2 b).1 hp hi (hz _) hZ _ hs
  refine ⟨p,u,P,hp,hi,hu,hd,hp₁,hp₂,hp₃,?_⟩
  intro a
  have h₀:∀ᶠ i in V,∀j:I b,‖push b (c i) j-u j‖<(1/2:ℝ)^a*(1/2):=by
    rw [eventually_all]
    intro j
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hu j)
      ((1/2:ℝ)^a*(1/2)) (by positivity)
  filter_upwards [hh,he,ht,h₀] with i hh' hi' hi₁ hi₂
  obtain ⟨h,eh⟩:=hh'
  refine ⟨h,eh,projected_transfer s hg hv (shrink h) h (hz _) hi₁.2 hZ hi'.1 hi'.2.2
    (l:=fun j=>(u j:k)) (by rw [eh];exact hp₁) hp₂ (by rw [eh];exact hp₃) a ?_⟩
  intro j
  rw [←push_cast,←PadicInt.coe_sub,PadicInt.norm_coe]
  exact (hi₂ j).le

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.pin_clock
#print axioms DotsCT.LocalTwo.Unram.Generator.clock_limit
#print axioms DotsCT.LocalTwo.Unram.Generator.push_cast
#print axioms DotsCT.LocalTwo.Unram.Generator.push_small
#print axioms DotsCT.LocalTwo.Unram.Generator.project_clock
#print axioms DotsCT.LocalTwo.Unram.Generator.receipt
end