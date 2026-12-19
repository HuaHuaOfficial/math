import ReciprocalSums.DescentCohomology.CTRidge
import ReciprocalSums.DescentCohomology.CTReceipt
import ReciprocalSums.DescentCohomology.CTSlice

/-!
# Descending only the tame clock

The dyadic quotient is *not* made smaller. Its ramified action is
retained exactly while tame heights grow. In particular a finite
Frobenius test is only used on the unramified coordinate.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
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

def keep (n:ℕ) (e:b≤h) : I n×I h→+I n×I b :=
  (AddMonoidHom.id _).prodMap (shrink e)

def combine (t:G₂→*Multiplicative (I n)) (p:G₂→*Multiplicative (I h)) :
    G₂→*Multiplicative (I n×I h) where
  toFun σ:=Multiplicative.ofAdd ((t σ).toAdd,(p σ).toAdd)
  map_one' := by simp
  map_mul' _ _ := by simp; rfl

theorem keep_combine (e:b≤h) (t:G₂→*Multiplicative (I n)) (p:G₂→*Multiplicative (I h)) :
    project (keep n e) (combine t p)=combine t (project (shrink e) p) := by
  exact MonoidHom.ext fun _=>rfl

theorem keep_inertia (e:b≤h) (c:Oˣ) :
    (keep n e).comp (inertiaAddress c n h)=inertiaAddress c n b := by
  apply AddMonoidHom.ext
  intro i
  exact Prod.ext rfl (map_zero (shrink e))

theorem keep_coeff (e:b≤h) (x:I n×I h→O) :
    Tr (keep n e) O x=(fun j:I n×I b=>push b (fun k=>x (j.1,k)) j.2) := by
  funext j
  change Integral.pile (keep n e) x j=_
  rw [Integral.pile,Fintype.sum_prod_type,push,dite_eq_left e,ReciprocalSums.DescentCohomology.Ink.fold]
  rw [sum_eq_single j.1]
  · apply sum_congr rfl
    intro k _
    split_ifs with h₀ h₁ h₂
    · rfl
    · exact False.elim (h₁ (congrArg Prod.snd h₀))
    · exact False.elim (h₀ (Prod.ext rfl h₂))
    · rfl
  · intro i _ hneq
    apply sum_eq_zero
    intro k _
    exact ite_eq_right (fun hh=>hneq (congrArg Prod.fst hh))
  exact fun h'=>False.elim (h' (mem_univ _))

theorem keep_limit (hh:Tendsto H V atTop)
    (x:∀i,I n×I (H i)→O) (P:I n→Tape)
    (hx:∀j:I n,Tendsto (fun i=>stamp (fun k=>x i (j,k))) V (𝓝 (P j))) (b:ℕ) :
    ∃z:I n×I b→O,
      Tendsto (fun i (j:I n×I b)=>push b (fun k=>x i (j.1,k)) j.2) V (𝓝 z) ∧
      ∀j:I n,wrap b ∣ P j-stamp (fun k=>z (j,k)) := by
  choose u hu hd _hu using fun j=>fixed_period hh (fun i k=>x i (j,k)) (hx j) b
  refine ⟨fun j=>u j.1 j.2,tendsto_pi_nhds.mpr (fun j=>tendsto_pi_nhds.mp (hu j.1) j.2),hd⟩

theorem keep_row (sm:Sample K ε m) (hv:Compatible f v) (e:b≤h) (hn:n≤b)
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
  refine ⟨ht,thin_trace sm (keep n e) hy,?_⟩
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

theorem fixed_strait (sm:Sample K ε m) (hf:cyclo 2 f) (hv:Compatible f v)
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
    exact keep_row sm hv e hn he' h.1 h.2.1 h.2.2
  obtain ⟨Q,h₃,h₄,h₅,h₆⟩:=fixed_row sm hZ ready hz
  refine ⟨p',z,Q,h₁,h₂,hdiv,h₃,h₄,h₅,fun a=>?_⟩
  filter_upwards [he,h₆ a] with i hi hi'
  obtain ⟨e,h⟩:=hi
  exact ⟨e,h,by simpa only [J,dite_eq_left e] using hi'⟩

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
