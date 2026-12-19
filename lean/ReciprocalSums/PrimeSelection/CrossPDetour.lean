import ReciprocalSums.PrimeSelection.CrossPFresh
import ReciprocalSums.PrimeSelection.CrossPWindow

/-! A returning detour removes bad chart reductions, with one
loss independent of the fresh characteristic and the previous depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Γ Quad)
open ReciprocalSums.Frobenius (AA ZI)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Form)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu (Tables)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return (js raised JFrob j_pair)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model Ready)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (Edge Original Safety C2 visit)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open scoped Classical
variable {ιc:AA→+*ℂ} {N p q B r:ℕ} {T S:Tables ιc N}
    {M:Model} {k:Type} [Field k] {ρ:ZI→+*k}
    {α β:ℚ} {D:ComplexFrame α β} {b:ℕ→ℤ} {c:ℂ} {hN:1<N}
    [Fact p.Prime] [Fact q.Prime] [CharP k q]
    {γ:Γ ℚ} {f:Geom α β→+fiber α β q k}
    (hp:2<p) (hn:¬p∣N) (hc:¬p∣q)

def frobMap (f:Geom α β→+fiber α β q k) :
    Geom α β→+fiber α β q k :=
  (Series.power k (muBar α q) (muBar β q)).comp f

variable {hq:2<q} {hnq:¬q∣N}
theorem edge_agree (E':Edge q T S)
    (h:D.Param M hN b c) (hd:(E (ι ℚ α) (ι ℚ β)).Δ≠0) (hm:(max α.den β.den)<q)
    (hf:(E (muBar α q) (muBar β q)).Δ≠0) (red:Reduction α β q ρ γ f)
    (ht:JFrob T hq hnq ρ) (hr:Regular M α β T) (hr':Ready M ρ T) :
    f (image M α β S)=frobMap f (image M α β T) := by
  obtain ⟨i,hi⟩ := E'.reindex hq hnq hN
  have hx : image M α β S=image M α β (raised T hq hnq i) := by rw [image,image,hi]
  rw [hx]
  exact (frobenius_image M hq hnq hd hm hf red ht hr hr'
    (fun _=>ComplexFrame.param_eq h _) i).2

include hp hn hc in
theorem edge_detour (E':Edge q T S) {hp₂:1<p^2}
    (h:D.Param M hN b c) (hallow:Allow N b) (hd:(E (ι ℚ α) (ι ℚ β)).Δ≠0)
    (hm:(max α.den β.den)<q) (hf:(E (muBar α q) (muBar β q)).Δ≠0) (red:Reduction α β q ρ γ f)
    (hs:Safety M N p B hp₂ ιc) (hb:B<q)
    (ht:JFrob T hq hnq ρ) (hu:∀i j,JFrob (C2 hp hn T i j) hq hnq ρ)
    (hT:Window M α β T hp hn) (hS:Window M α β S hp hn) :
    f (loss α β p • image M α β S)=Series.power k (muBar α q) (muBar β q)
      (f (loss α β p • image M α β T)) := by
  change f (loss α β p • image M α β S)=frobMap f (loss α β p • image M α β T)
  rw [map_zsmul,map_zsmul]
  by_cases hr:Ready M ρ T
  · rw [edge_agree E' h hd hm hf red ht hT.1 hr]
  let e := E'.perm hc
  let g (i:Option (ZMod p)) := (E'.up hp hn hc i).perm hc
  let H (i j:Option (ZMod p)) :=
    f (image M α β (C2 hp hn S (e i) (g i j))) -
    frobMap f (image M α β (C2 hp hn T i j))
  let R := f (image M α β S)-frobMap f (image M α β T)
  have hs₁ (i:Option (ZMod p)) : ∑ j,H i j=R := by
    obtain ⟨j,hj,hj'⟩ := visit hp hn hN hs hb ht hu hr i
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · obtain ⟨hl,hr⟩ := E'.returned hp hn hc i j hj
      unfold R H C2
      simp only [image,hl,hr,e,g]
    · intro l _ hl
      exact sub_eq_zero.mpr (edge_agree ((E'.up hp hn hc i).up hp hn hc l)
        h hd hm hf red (hu i l) (hT.2.2 i l) (hj' l hl))
  have hs₂ : (∑ i,∑ j,H i j)=(Series.pointTrace (E α β) p)^2 • R := by
    unfold H R
    simp only [Finset.sum_sub_distrib,smul_sub]
    exact congrArg₂ (· - ·) (hS.total h hallow f e g)
      (hT.total h hallow (frobMap f) (Equiv.refl _) (fun _=>Equiv.refl _))
  have hs₃:(Series.pointTrace (E α β) p)^2 • R=((p:ℤ)+1) • R := by
    rw [←hs₂]
    simp only [hs₁,Finset.sum_const,Finset.card_univ,Fintype.card_option,ZMod.card]
    rw [←Nat.cast_add_one,natCast_zsmul]
  rw [←sub_eq_zero,←smul_sub]
  exact show loss α β p • R=0 by rw [loss,sub_smul,hs₃,sub_self]

variable [IsAlgClosed k] [NeZero N] {W:Form r N} {χ:Quad ℚ}

theorem original_detour (h:Original q ρ W.w T) (E':Edge q T S)
    {σ:inertiaOver χ ρ} (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hp:2<p) (hn:¬p∣N) (hc:¬p∣q) (hq:2<q) (hnq:¬q∣N) {hp₂:1<p^2}
    (he:D.Param M hN b c) (ha:Allow N b) (hd:(E (ι ℚ α) (ι ℚ β)).Δ≠0)
    (hm:(max α.den β.den)<q) (hf:(E (muBar α q) (muBar β q)).Δ≠0) (red:Reduction α β q ρ γ f)
    (hs:Safety M N p B hp₂ ιc) (hb:B<q)
    (hT:Window M α β T hp hn) (hS:Window M α β S hp hn) :
    f (loss α β p • image M α β S)=Series.power k (muBar α q) (muBar β q)
      (f (loss α β p • image M α β T)) := by
  have hw:¬q∣p := by
    intro e
    have heq := (Nat.prime_dvd_prime_iff_eq (Fact.out:q.Prime) (Fact.out:p.Prime)).mp e
    exact hc (dvd_of_eq heq.symm)
  have hg (T:Tables ιc N) (h:Original q ρ W.w T) : JFrob T hq hnq ρ :=
    (j_pair (f:=W) hq hnq hi hσ h.top h.bot h.src h.tgt).2
  exact edge_detour hp hn hc E' he ha hd hm hf red hs hb (hg _ h)
    (fun i j=>hg _ ((h.step hq hp hn hw i).step hq hp hn hw j)) hT hS


end ReciprocalSums.CrossPrime.Triad
