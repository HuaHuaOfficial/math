import ReciprocalSums.PrimeSelection.CrossPWindow
import ReciprocalSums.CMForms.CMDepth

/-! Regularity and the genuine cyclic trace on every deep table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1170000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Quad)
open ReciprocalSums.Frobenius (AA ZI)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Form Oriented)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu (Tables oriented_chart)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return (js raised JOrbit)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
  (Model coords_map chart chart_val bothJ shaped chart_finite)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour (Depth Edge Matches)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver)
open UpperHalfPlane Filter
open scoped Classical
variable {A:Type} [CommRing A] {p q N n r:ℕ} {F:Form r N} {o:Oriented A F}
    {ιc:AA→+*ℂ} {T S:Tables ιc N} {M:Model} {α β:ℚ}
    {D:ComplexFrame α β} {b:ℕ→ℤ} {c:ℂ} {hN:1<N}

def Fully (o:Oriented A F) (n:ℕ) (M:Model) (α β:ℚ) (ιc:AA→+*ℂ) : Prop :=
  ∀ T:Tables ιc N,Depth o n T.src→Regular M α β T

theorem regular_tail (o:Oriented A F) (ιc:AA→+*ℂ)
    (he:D.Param M hN b c) (hd:(E (ι ℚ α) (ι ℚ β)).Δ≠0)
    (hhigh:∀ᶠ z:ℍ in atImInfty,chart M N z 2≠0) :
    ∃K:ℕ,∀n≥K,Fully o n M α β ιc := by
  obtain ⟨B,hB⟩ := chart_finite M hN hhigh
  obtain ⟨a,ha⟩ := Depth.avoid o B
  refine ⟨a,?_⟩
  intro n hn T h
  obtain ⟨C,hC⟩ := oriented_chart T hN
  have hz : Matches T.src C.z := ⟨C.w,C.nw,fun x => C.mem x⟩
  have hs : ιc ∘ js T=bothJ hN C.z := by
    refine shaped hN C.z C.w C.nw ?_ hC
    intro x
    simpa only [Nat.cast_one,div_one] using! C.mem x
  refine smooth_proj hd (ComplexFrame.param_eq he T) ⟨2,?_⟩
  intro h₀
  have hx : chart M N C.z 2=0 := by
    rw [chart_val M hN C.z,←hs,←coords_map,Function.comp_apply,h₀,map_zero]
  obtain ⟨γ,hγ⟩ := hB _ hx
  exact ha hn h hz γ hγ

theorem Fully.window [Fact p.Prime] (hf:Fully o n M α β ιc) (ht:Depth o n T.src)
    (hp:2<p) (hn:¬p∣N) : Window M α β T hp hn :=
  ⟨hf _ ht,fun i=>hf _ (ht.raise hp hn i),
    fun i j=>hf _ ((ht.raise hp hn i).raise hp hn j)⟩

variable {k:Type} [Field k] {ρ:ZI→+*k} {χ:Quad ℚ}
    {σ:inertiaOver χ ρ}

theorem edge_trace [Fact q.Prime] (E':Edge q T S) (h:Depth o n T.src)
    (hF:Fully o n M α β ιc) (hq:2<q) (hn:¬q∣N) (hg:JOrbit T hq hn σ)
    (he:D.Param M hN b c) (hb:Allow N b) (d:ℤ) :
    move α β (σ.val^(q+1)) (d • image M α β S)=d • image M α β S ∧
    orbitTrace σ.val (q+1) (d • image M α β S)=Series.pointTrace (E α β) q • (d • image M α β T) := by
  obtain ⟨l,hl⟩ := E'.reindex hq hn hN
  have hx : image M α β S=image M α β (raised T hq hn l) := by rw [image,image,hl]
  have hr : ∀i,Regular M α β (raised T hq hn i) := fun i=>hF _ (h.raise hq hn i)
  obtain ⟨hm,hs⟩ := cyclic_sum M hq hn hg hr l
  rw [ComplexFrame.geometric hq hn he hb (hF _ h) hr] at hs
  rw [hx,map_zsmul,hm]
  refine ⟨rfl,?_⟩
  rw [←smul_comm d (Series.pointTrace (E α β) q),←hs]
  unfold orbitTrace
  simp only [map_zsmul,Finset.smul_sum]

end ReciprocalSums.CrossPrime.Triad
