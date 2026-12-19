import ReciprocalSums.Descent.LocalRate
import ReciprocalSums.Descent.LocalBack
import ReciprocalSums.Descent.LocalSpin
import ReciprocalSums.Descent.LocalOrthogonal
import ReciprocalSums.WeilPairing.Away

/-! A single charge covers every odd place of the moving sample.
With one strict dyadic wall this forces a test against every shift
of the opposite localization; the test is uniform in the precision. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow Filter
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent
open scoped Classical Topology
variable {χ:Quad ℚ} {m ε d:ℚ} {n e k p c ℓ:ℕ} {a b:G}
variable {C D:Row m} {s t:G→ℕ} {H:Subgroup G} {S:Finset ℕ} {r:ℕ}

theorem moved (hc:Ready H t n e C) (j:ℕ) :
    Ready H t n e (move m j C):=by
  refine ⟨fun g hg=>⟨fun i hi=>(hc.support g hg).tail (i+j) (by omega),
    fun i=>(hc.support g hg).kill (i+j)⟩,fun i=>hc.loc (i+j),?_⟩
  intro g hg f hf
  funext i
  change C (g*f) (i+j)=skew m t n g (fun l=>C f (l+j)) i+C g (i+j)
  rw [hc.law g hg f hf,Pi.add_apply]
  simp only [skew_apply,add_right_comm i j]

def Unpriced (χ:Quad ℚ) (S:Finset ℕ) (r:ℕ) (C D:Row m) : Prop :=
  ∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→q≠r→∀g∈cutGroup χ,
    AtInertia q g→C g=0 ∧ D g=0

theorem Unpriced.shift (hz:Unpriced χ S r C D) (j:ℕ) :
    Unpriced χ S r (move m j C) D:=by
  intro q hq ho hS hr g hg hi
  obtain ⟨u,v⟩:=hz q ho hS hr g hg hi
  exact ⟨funext fun i=>congrFun u (i+j),v⟩

def Covers (χ:Quad ℚ) (S:Finset ℕ) (r c:ℕ) (m:ℚ) (hm:m≠0) (hl:m≠1) : Prop :=
  ∀{n e ℓ:ℕ} {t s:G→ℕ} {C D:Row m}, Dual (cutGroup χ) t s n e →
    Ready (cutGroup χ) t n e C → Ready (cutGroup χ) s n e D →
    Unpriced χ S r C D → n*c^2≤ℓ →
    OddZero χ (2^e) (ReciprocalSums.WeilPairing.Clock.mix hm hl s n e C (((2:ℕ)^ℓ) • D))

theorem all_places {I:Type} {L:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {τ:Γ ℚ}
    (sm:Sample k ε m)
    (hp:Tendsto r L atTop) (hr:∀n,∀ᶠ i in L,r i≡1 [MOD (2^n)])
    (hχ:Cuts (-(p:ℚ)) χ) {g:I→cutGroup χ}
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i).val)
    (hg:Tendsto (fun i=>J_matrix sm (g i).val) L (𝓝 (J_matrix sm τ)))
    (hd:(J_matrix sm τ).det=1) (hτ:(J_matrix sm τ).trace≠2) (S:Finset ℕ) :
    ∃c:ℕ,∀ᶠ i in L,Covers χ S (r i) c m sm.gates.1.ne' sm.gates.2.1.ne:=by
  obtain ⟨u,hu⟩:=Moving.all_odd sm hp hr hχ (g:=g) hf hg hd hτ S
  refine ⟨u,hu.mono fun i h=>?_⟩
  intro n e ℓ t s C D ht hC hD hz hℓ q hq ho z
  rw [at_mix sm.gates.1.ne' sm.gates.2.1.ne (site q) z
    (place_ne_zero (site q) sm.gates.1.ne') (place_ne_one (site q) sm.gates.2.1.ne)]
  exact h ht hC hD hz hℓ q ho z

theorem of_prices (sm:Sample k ε m)
    (h:∀q:ℕ,∀[Fact q.Prime],q≠2→q∈insert r S→∀a:G,∀e:ℕ,
      Nat.card (ReciprocalSums.WeilPairing.Clock.Fixed (m:ℚ_[q]) ((cutGroup χ).comap (atVertex q a).toMonoidHom) e)≤c) :
    Covers χ S r c m sm.gates.1.ne' sm.gates.2.1.ne:=by
  intro n e ℓ t s C D ht hC hD hz hℓ q hq ho z
  rw [at_mix sm.gates.1.ne' sm.gates.2.1.ne (site q) z
    (place_ne_zero (site q) sm.gates.1.ne') (place_ne_one (site q) sm.gates.2.1.ne)]
  by_cases hq':q∈insert r S
  · exact Moving.paid_at sm q ho z ht hC hD (h q ho hq' z e) hℓ
  have hn:q≠r ∧ q∉S:=by simpa using hq'
  apply Unramified.global_rows q ho (Center.cut_open χ) z (place_ne_zero (site q) sm.gates.1.ne')
    (place_ne_one (site q) sm.gates.2.1.ne) ht hC (hD.scale ((2:ℕ)^ℓ))
  intro g hg hI
  obtain ⟨u,v⟩:=hz q ho hn.2 hn.1 g hg hI
  exact ⟨u,by rw [Pi.smul_apply,v,smul_zero]⟩

variable {hm:m≠0} {hl:m≠1}
lemma pass_moved (v:Site) (a:G) (C:Row m) (j:ℕ) :
    pass v a (move m j C)=move (placeMap v m) j (pass v a C):=by
  funext g k
  rfl

theorem Covers.against (co:Covers χ S r c m hm hl) (hd:d<0) (hχ:Cuts d χ)
    (ht:∀σ,twistedRes dyad b σ∈cutGroup χ) (hn:χ a≠χ b)
    (hs:Dual (cutGroup χ) t s n e) (hC:Ready (cutGroup χ) t n e C)
    (hD:Ready (cutGroup χ) s n e D) (hz:Unpriced χ S r C D)
    (hw:pass dyad b C∈Walls (placeMap dyad m) (t ∘ twistedRes dyad b) n e)
    (hℓ:n*c^2≤ℓ) :
    Against (place_ne_zero dyad hm) (place_ne_one dyad hl) (s ∘ twistedRes dyad a)
      n e (((2:ℕ)^ℓ) • pass dyad a D) (pass dyad a C):=by
  intro j
  rw [←Moving.pass_scale]
  have hw':pass dyad b (move m j C)∈Walls (placeMap dyad m) (t ∘ twistedRes dyad b) n e:=by
    rw [pass_moved]
    exact Walls_step hw j
  have H:=twin_test hm hl hd hχ ht hn hs (moved hC j) (hD.scale ((2:ℕ)^ℓ))
    (co hs (moved hC j) hD (hz.shift j) hℓ) hw'
  rw [pass_moved] at H
  exact H

end ReciprocalSums.EllipticCurves.Tower.Binary.Compass
end

/-! Relative reciprocity at a fixed width and precision. Moving the
odd-place price to the variable row preserves the chosen Kummer point
and the logarithm of the original opposite table. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow Compass
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]

section
variable {B:Type} [Field B] [CharZero B] {u:B} {n e:ℕ}
variable {t s:Γ B→ℕ} {C D:Row u} (hm:u≠0) (hl:u≠1)

lemma transfer_form {x y:ℕ→Geom u} (hx:Fit n e x) (hy:Fit n e y) (ℓ:ℕ) :
    form hm hl n e (ℓ • x) y=form hm hl n e x (ℓ • y):=by
  induction ℓ with
  | zero=>
    let z:ℕ→Geom u:=0
    have hz:Fit n e z:=Fit.zero
    have he:=form_left hm hl hz hz hy
    have he':=form_right hm hl hx hz hz
    simp only [show z=0 from rfl,add_zero] at he he'
    have hu:form hm hl n e 0 y=0:=add_left_cancel (he.symm.trans (add_zero _).symm)
    have hv:form hm hl n e x 0=0:=add_left_cancel (he'.symm.trans (add_zero _).symm)
    rw [zero_smul,zero_smul,hu,hv]
  | succ ℓ ih=>
    rw [succ_nsmul,succ_nsmul,form_left hm hl (hx.scale ℓ) hx hy,
      form_right hm hl hx (hy.scale ℓ) hy,ih]

lemma transfer_test (hc:Ready ⊤ t n e C) (hd:Ready ⊤ s n e D) {ℓ:ℕ}
    (h:Against hm hl s n e (ℓ • D) C) : Against hm hl s n e D (ℓ • C):=by
  intro b
  have he:ReciprocalSums.WeilPairing.Clock.mix hm hl s n e (move u b (ℓ • C)) D=
      ReciprocalSums.WeilPairing.Clock.mix hm hl s n e (move u b C) (ℓ • D):=by
    funext g f
    rw [ReciprocalSums.WeilPairing.Clock.mix,ReciprocalSums.WeilPairing.Clock.mix,map_nsmul,Pi.smul_apply,Pi.smul_apply,map_nsmul]
    exact congrArg Additive.toMul (transfer_form hm hl
      ((moved_ready hc b).support g trivial) ((hd.support f trivial).skewed s g) ℓ)
  rw [he]
  exact h b
end

variable {χ:Quad ℚ} {m:ℚ} {n e d r c ℓ:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F' : cutField χ→+*k} {S:Finset ℕ}
    {x y:Row (m:cutField χ)} {s t:Γ (cutField χ)→ℕ}
    {hm:m≠0} {hl:m≠1}

theorem ready_at (he:Intertwines i ρ) (hρ:Continuous ρ) (F:cutField χ→+*k)
    (hx:Ready ⊤ t n e x) :
    Ready ⊤ (t ∘ resGal F) n e (locate m F x):=by
  obtain ⟨A⟩:=anchor he hρ
  obtain ⟨a,ha⟩:=align i F
  have h:= (ready_home A he hx).at_place dyad a⁻¹
  have hh:∀σ,twistedRes dyad a⁻¹ σ∈cutGroup χ:=by
    intro σ
    change a⁻¹*resGal (Rat.castHom k) σ*(a⁻¹)⁻¹∈_
    rw [inv_inv];exact ha.inside he σ
  rw [onto hh,ha.place_clock A he,ha.place_row A he] at h
  exact h

theorem against [Fact r.Prime] (he:Intertwines i ρ) (hρ:Continuous ρ)
    (hd:0<d) (hχ:Cuts (-(d:ℚ)) χ) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (co:Covers χ S r c m hm hl) (hℓ:n*c^2≤ℓ) (hf:F≠F')
    (hs:Dual ⊤ t s n e) (hx:Ready ⊤ t n e x) (hy:Ready ⊤ s n e y)
    (hz:∀g∈outside ρ r S,x g=0 ∧ y g=0)
    (hw:locate m F' x∈Walls (m:k) (t ∘ resGal F') n e) :
    Against (place_ne_zero dyad hm) (place_ne_one dyad hl) (s ∘ resGal F)
      n e (locate m F y) (((2:ℕ)^ℓ) • locate m F x):=by
  obtain ⟨A⟩:=anchor he hρ
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨b,hb⟩:=align i F'
  have hm' : -(d:ℚ)<0:=neg_lt_zero.mpr (by exact_mod_cast hd)
  have hb':∀σ,twistedRes dyad b⁻¹ σ∈cutGroup χ:=by
    intro σ
    change b⁻¹*resGal (Rat.castHom k) σ*(b⁻¹)⁻¹∈_
    rw [inv_inv];exact hb.inside he σ
  have hn:χ a⁻¹≠χ b⁻¹:=by simpa only [map_inv,ne_eq,inv_inj] using ha.sign hb hf
  have hu:Unpriced χ S r (returnRow i m A x) (returnRow i m A y):=by
    intro p hp ho hq hr g hg hi
    exact ⟨vanish A hχ he hS hx (fun u v=>(hz u v).1) p ho hq hr g hg hi,
      vanish A hχ he hS hy (fun u v=>(hz u v).2) p ho hq hr g hg hi⟩
  have hw':pass dyad b⁻¹ (returnRow i m A x)∈
      Walls (placeMap dyad m) ((t ∘ A.pull) ∘ twistedRes dyad b⁻¹) n e:=by
    rw [hb.place_row A he,hb.place_clock A he]
    exact hw
  have H:=co.against hm' hχ hb' hn (dual_home A hs) (ready_home A he hx)
    (ready_home A he hy) hu hw' hℓ
  rw [ha.place_row A he,ha.place_row A he,ha.place_clock A he] at H
  exact transfer_test _ _ (ready_at he hρ F hx) (ready_at he hρ F hy) H

end ReciprocalSums.EllipticCurves.Tower.Binary.Port
end

/-! A uniform finite-precision singular label bound for a family of
genuine strict rows. The width, the number of leading zero coefficients,
the valuation bound and the odd-place price can be fixed before precision.
No use of an infinite-level Kummer kernel is made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube
open ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow Compass ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Descent ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
variable {χ:Quad ℚ} {m ε:ℚ} {n b e d r c K h j:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F' : cutField χ→+*k} {S:Finset ℕ}
    {D:Row (m:cutField χ)} {T U:Γ (cutField χ)→ℕ}
    {g:Γ k} {Z:Points (m:Cp)→+Cp} {Y:Row (m:k)}
    {t u:Γ k→*Multiplicative (Index h)}

theorem meter [Fact r.Prime] (he:Intertwines i ρ) (hρ:Continuous ρ)
    (hd:0<d) (hχ:Cuts (-(d:ℚ)) χ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (s:Sample K ε m) (co:Covers χ S r c m s.gates.1.ne' s.gates.2.1.ne) (hf:F≠F')
    (hs:Dual ⊤ T U (n+1+b) e)
    (hy:Ready ⊤ U (n+1+b) e D) (hys:∀σ∈outside ρ r S,D σ=0)
    (ht:T ∘ resGal F=clock t) (hu:U ∘ resGal F=clock u)
    (hg:cyclo 2 g) (ht':IsLocallyConstant t) (hu':IsLocallyConstant u)
    (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+1+b)≤h)
    (hn:locate m F D∈Native m (clock u) h (n+1+b) e)
    (hw:Y∈Walls (m:k) (clock u) (n+1+b) e)
    (hz:move (m:k) (n+1) (locate m F D-Y)=0)
    {L:Points (m:k)→+k} (hL:IsQLog L)
    {P:Points (m:k)} (hj:(1/2:ℝ)^j≤‖L P‖)
    {Q:Geom (m:k)} (hQ:((2:ℕ)^e) • Q=base (m:k) P)
    (hP:∀σ,((16:ℕ)^b • (locate m F D-Y)) σ n=act (m:k) σ Q-Q)
    {I:Type} (X:I→Row (m:cutField χ)) (hc:∀l,Ready ⊤ T (n+1+b) e (X l))
    (hx:∀l,∀σ∈outside ρ r S,X l σ=0)
    (hb:∀l,locate m F' (X l)∈Walls (m:k) (T ∘ resGal F') (n+1+b) e) :
    ∃φ:I→Fin (2^(e*b)),∀l q,φ l=φ q→
      (2:ℕ)^((j+7)*(n+1)+6*b+(n+1+b)*c^2) • locate m F (X l-X q)∈
        Native m (clock t) h (n+1+b) e:=by
  obtain ⟨hm,hl,h4⟩:=ReciprocalSums.DescentCohomology.LocalTwo.data s
  let ℓ:ℕ:=(n+1+b)*c^2
  let W:I→Row (m:k):=fun l=>((2:ℕ)^ℓ) • locate m F (X l)
  have hW (l:I):Ready ⊤ (clock t) (n+1+b) e (W l):=by
    rw [←ht]
    exact (ready_at he hρ F (hc l)).scale _
  have hA (l:I):Against hm hl (clock u) (n+1+b) e (locate m F D) (W l):=by
    rw [←hu]
    exact against he hρ hd hχ hS co le_rfl hf hs (hc l) hy
      (fun σ h=>⟨hx l σ h,hys σ h⟩) (hb l)
  obtain ⟨φ,hφ⟩:=Native.compare hm hl s hg ht' hu' ho hi hZ hh hn hw hz h4 hL hj hQ hP W hW hA
  refine ⟨φ,fun l q h=>?_⟩
  rw [pow_add,mul_smul,map_sub,smul_sub]
  exact hφ l q h

end ReciprocalSums.EllipticCurves.Tower.Binary.Port
