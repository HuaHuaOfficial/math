import ReciprocalSums.PrimeSelection.CrossPHecke
import ReciprocalSums.CMForms.CMDetour

/-! Two genuine returning moves in the cyclic p-neighbour table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu (Tables)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return (raised)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour (C2)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow)
open scoped Classical
variable {ιc:AA→+*ℂ} {N p:ℕ} {T:Tables ιc N} {M:Model} {α β:ℚ}
    {D:ComplexFrame α β} {b:ℕ→ℤ} {c:ℂ} {hN:1<N} [Fact p.Prime]

def loss (α β:ℚ) (p:ℕ) [Fact p.Prime] : ℤ :=
  (Series.pointTrace (E α β) p)^2 - ((p:ℤ)+1)

theorem loss_ne (α β:ℚ) (hp:3<p) : loss α β p≠0 := by
  intro he
  have h : (Series.pointTrace (E α β) p)^2=(p:ℤ)+1 := sub_eq_zero.mp he
  have hn : (Series.pointTrace (E α β) p).natAbs ^ 2=p+1 := by
    have h' := congrArg Int.natAbs h
    rw [Int.natAbs_pow,←Nat.cast_add_one,Int.natAbs_natCast] at h'
    exact h'
  generalize (Series.pointTrace (E α β) p).natAbs=t at hn
  have ht:2<t := by nlinarith
  have hf : p=(t-1)*(t+1) := by
    zify [show 1≤t by omega] at hn ⊢
    nlinarith
  have hv := (Fact.out:p.Prime).eq_one_or_self_of_dvd (t-1) ⟨t+1,hf⟩
  rcases hv with ho|ho
  · omega
  · nlinarith

def Window (M:Model) (α β:ℚ) (T:Tables ιc N) (hp:2<p) (hn:¬p∣N) : Prop :=
  Regular M α β T ∧ (∀i,Regular M α β (raised T hp hn i)) ∧
    ∀i j,Regular M α β (C2 hp hn T i j)

theorem Window.step {hp:2<p} {hn:¬p∣N}
    (hw:Window M α β T hp hn) (h:D.Param M hN b c) (hb:Allow N b)
    {G:Type*} [AddCommGroup G] (F:Geom α β→+G) (i:Option (ZMod p)) :
    (∑ j,F (image M α β (C2 hp hn T i j)))=
      Series.pointTrace (E α β) p • F (image M α β (raised T hp hn i)) := by
  unfold C2
  rw [← map_sum,ComplexFrame.geometric hp hn h hb (hw.2.1 i) (hw.2.2 i),map_zsmul]

theorem Window.total {hp:2<p} {hn:¬p∣N}
    (hw:Window M α β T hp hn) (h:D.Param M hN b c) (hb:Allow N b)
    {G:Type*} [AddCommGroup G] (F:Geom α β→+G) (e:Equiv.Perm (Option (ZMod p)))
    (g:Option (ZMod p)→Equiv.Perm (Option (ZMod p))) :
    (∑ i,∑ j,F (image M α β (C2 hp hn T (e i) (g i j))))=
      (Series.pointTrace (E α β) p)^2 • F (image M α β T) := by
  calc
    _ = ∑ i, Series.pointTrace (E α β) p • F (image M α β (raised T hp hn (e i))) := by
      refine Finset.sum_congr rfl (fun i _=>?_ )
      exact (Equiv.sum_comp (g i) (fun j=>F (image M α β (C2 hp hn T (e i) j)))).trans
        (hw.step h hb F (e i))
    _ = _ := by
      rw [← Finset.smul_sum,Equiv.sum_comp e (fun i=>F (image M α β (raised T hp hn i))),
        ← map_sum,ComplexFrame.geometric hp hn h hb hw.1 hw.2.1,map_zsmul,←mul_smul,pow_two]

end ReciprocalSums.CrossPrime.Triad
