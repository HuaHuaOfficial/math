import ReciprocalSums.Cohomology.CrossMTransfer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.CrossDyad.Node
variable {g₀:ℕ}
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Filter
open ReciprocalSums.Selmer CM.AxisPair CM.AxisPair.Solving ReciprocalSums.Frobenius Finset
open ReciprocalSums.DescentCohomology.Ink PowerSeries.WithPiTopology
open scoped Classical Topology PowerSeries.WithPiTopology
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {m ε:ℚ} {n b h K:ℕ} {Z:Points (m:C₂)→+C₂}
  {ζ:A₂} {γ:I n→G₂} {f:G₂} {v:ℕ→L} {c:Oˣ}
  {ι:Type} {V:Ultrafilter ι} {H:ι→ℕ}
theorem node_keep_row (sm:Depth (m:ℂ_[2]) g₀) (hv:Compatible f v) (e:b≤h) (hn:n≤b)
    {t:G₂→*Multiplicative (I n)} {p:G₂→*Multiplicative (I h)} {p':G₂→*Multiplicative (I b)}
    (he:project (shrink e) p=p')
    {Y:I n×I h→Geom (m:k₂)} {x:I n×I h→O}
    (hs:Shift (combine t p) Y) (hy:∀j,thin m (Y j))
    (hb:Rebuilt m Z Y γ ζ (inertiaAddress c n h) f (v h) h ((combine t p) f).toAdd x) :
    let R:=Tr (keep n e) _ Y
    Shift (combine t p') R ∧ (∀j,thin m (R j)) ∧
      Rebuilt m Z R γ ζ (inertiaAddress c n b) f (v b) b ((combine t p') f).toAdd
        (fun j:I n×I b=>push b (fun k=>x (j.1,k)) j.2) := by
  subst p'
  intro R
  have ht:=projected (keep n e) hs
  rw [keep_combine] at ht
  refine ⟨ht,node_thin_trace sm (keep n e) hy,?_⟩
  have hd (d:I n×I b) : (2:ℕ)^b • d=0 := by
    have H (a:ℕ) (j:I a) : (2:ℕ)^a • j=0:=by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    apply Prod.ext
    · change (2:ℕ)^b • d.1=0
      obtain ⟨w,hw⟩:=pow_dvd_pow 2 hn
      rw [hw,mul_comm,mul_smul,H,smul_zero]
    exact H b d.2
  have ht':=hb.pile (keep n e) (inertiaAddress c n h) hv e (hd _)
  rw [keep_inertia] at ht'
  rw [←keep_coeff e x]
  exact ht'

theorem node_fixed_strait (sm:Depth (m:ℂ_[2]) g₀) (hf:cyclo 2 f) (hv:Compatible f v)
    (hZ:NormalLog (m:=m) Z) (hh:Tendsto H V atTop)
    (t:G₂→*Multiplicative (I n))
    (p:∀i,G₂→*Multiplicative (I (H i))) (Y:∀i,I n×I (H i)→Geom (m:k₂))
    (x:∀i,I n×I (H i)→O) (P:I n→Tape)
    (hx:∀j:I n,Tendsto (fun i=>stamp (fun k=>x i (j,k))) V (𝓝 (P j)))
    (hp:∀ᶠ i in V,IsLocallyConstant (p i) ∧ ∀σ∈inertia,p i σ=1)
    (hY:∀ᶠ i in V,Shift (combine t (p i)) (Y i) ∧ (∀j,thin m (Y i j)) ∧
      Rebuilt m Z (Y i) γ ζ (inertiaAddress c n (H i)) f (v (H i)) (H i)
        ((combine t (p i)) f).toAdd (x i))
    (hn:n≤b) :
    ∃(p':G₂→*Multiplicative (I b)) (z:I n×I b→O) (Q:I n×I b→Geom (m:k₂)),
      IsLocallyConstant p' ∧ (∀σ∈inertia,p' σ=1) ∧
      (∀j:I n,wrap b ∣ P j-stamp (fun k=>z (j,k))) ∧
      Shift (combine t p') Q ∧ (∀j,thin m (Q j)) ∧
      Rebuilt m Z Q γ ζ (inertiaAddress c n b) f (v b) b ((combine t p') f).toAdd z ∧
      ∀a:ℕ,∀ᶠ i in V,∃e:b≤H i,project (shrink e) (p i)=p' ∧
        LocalDiff a (Tr (keep n e) _ (Y i)) Q (fun σ=>(combine t p' σ).toAdd) := by
  obtain ⟨p',h₁,h₂,he⟩:=project_clock hf p hh hp b
  obtain ⟨z,hz,hdiv⟩:=keep_limit hh x P hx b
  let J (i:ι) : I n×I b→Geom (m:k₂) :=
    if e:b≤H i then Tr (keep n e) _ (Y i) else 0
  have ready : ∀ᶠ i in V,Shift (combine t p') (J i) ∧ (∀j,thin m (J i j)) ∧
      Rebuilt m Z (J i) γ ζ (inertiaAddress c n b) f (v b) b ((combine t p') f).toAdd
        (fun j:I n×I b=>push b (fun k=>x i (j.1,k)) j.2) := by
    filter_upwards [he,hY] with i hi h
    obtain ⟨e,he'⟩:=hi
    rw [show J i=Tr (keep n e) _ (Y i) from dite_eq_left e]
    exact node_keep_row sm hv e hn he' h.1 h.2.1 h.2.2
  obtain ⟨Q,h₃,h₄,h₅,h₆⟩:=node_fixed_row sm hZ ready hz
  refine ⟨p',z,Q,h₁,h₂,hdiv,h₃,h₄,h₅,fun a=>?_⟩
  filter_upwards [he,h₆ a] with i hi hi'
  obtain ⟨e,h⟩:=hi
  exact ⟨e,h,by simpa only [J,dite_eq_left e] using hi'⟩


end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
