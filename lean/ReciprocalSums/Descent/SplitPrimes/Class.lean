import ReciprocalSums.Descent.SplitPrimes.Joint
import ReciprocalSums.Descent.SplitPrimes.Cocycle
import ReciprocalSums.Descent.SplitPrimes.Center
import ReciprocalSums.LocalFields.OneDigits

/-! Both centers in the same finite coefficient system. No rationalization:
the whole translated row has a compatible family of integral Kummer cocycles,
and its group-ring augmentation represents the actual geometric sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical ReciprocalSums.EllipticCurves.Center.System Topology

namespace Integral
variable {B:Type} [AddCommGroup B] [Fintype B] {χ:Quad ℚ} {m:ℚ}
   {J:Type} [Fintype J]

def Entry (hm:m≠0) (hl:m≠1) (u:cutGroup χ→*Multiplicative B)
    (c:J→B) (X:J→Geom m) (Y:Geom m) : Prop :=
    let D:=ordinary m
    let R:=fun (n:ℕ) (s:B)=>halves (ReciprocalSums.Selmer.geometric_half hm hl) (pile c X s) n
    let z:=fun n=>cob D u (R n)
    (∀n g s,(2:ℕ)^n • z n g s=0) ∧
    (∀n g s,(2:ℕ) • z (n+1) g s=z n g s) ∧
    (∀n s,IsLocallyConstant (fun g=>z n g s)) ∧
    (∀n g t s,z n (g*t) s=D.ρ g.val (z n t (s-(u g).toAdd))+z n g s) ∧
    (∀n v a,∃Q:B→D.B v,∀(σ:Γ (atSite v)) (g:cutGroup χ),
      g.val=a⁻¹*resGal (placeMap v) σ*a → ∀s:B,
        D.ρv v σ (Q (s-(u g).toAdd))-Q s =
          D.r v (D.ρ a (z n g s))) ∧
    ∀n,∃f:D.hcycles χ,(∀g:cutGroup χ,f.val g.val=∑s,z n g s) ∧
      D.HLevel χ Y n (D.hcls χ f)

theorem register (hm:m≠0) (hl:m≠1)
    (u:cutGroup χ→*Multiplicative B) (hu:IsLocallyConstant u)
    (c:J→B) (X:J→Geom m) {Y:Geom m} (ht:(∑i,X i)=Y)
    (h:∀g:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u g).toAdd ∧
       move m g (X i)=X (τ i)) :
    Entry hm hl u c X Y := by
  subst Y
  exact true_points hm hl u hu c X h

theorem Entry.augmented {hm:m≠0} {hl:m≠1}
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}
    (h:Entry hm hl u c X Y) (n:ℕ) {x:(ordinary m).HSel χ}
    (hx:(ordinary m).HLevel χ Y n x) :
    let D:=ordinary m
    let R:=fun s:B=>halves (ReciprocalSums.Selmer.geometric_half hm hl) (pile c X s) n
    ∃f:D.hcycles χ,(∀g:cutGroup χ,f.val g.val=∑s,cob D u R g s) ∧ D.hcls χ f=x := by
  obtain ⟨f,hf,hf'⟩:=h.2.2.2.2.2 n
  exact ⟨f,hf,hf'.unique hx⟩

end Integral

namespace Angle
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
   {p N n q r h:ℕ} [Fact r.Prime] {f:Form p N} {o:Oriented A f} {π:A→+*ZMod N}
   {P:Split A r} {R:Reps A N q} {χ:Quad ℚ} {ιc:AA→+*ℂ} {e:A→+*ℤ_[2]} {m:ℚ}
   {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
   {z:ClassGroup A→ℤ_[2]} {ρ:cutGroup χ→*Multiplicative (ZMod (2^h))}
   {b:cutGroup χ→*Multiplicative ℤ_[2]}

def pay (ιc:AA→+*ℂ) (M:Model) (m:ℚ) (w:ℤ) (o:Oriented A f)
    (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r) (i:Pair A r) : Geom m :=
  w • read ιc M m (point π o (layer R P i))

def raised (ιc:AA→+*ℂ) (M:Model) (m:ℚ) (w:ℤ) (o:Oriented A f)
    (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r) (D:Fibre e o n)
    (i:Disk A n×(ZMod r)ˣ) : Geom m :=
  w • read ιc M m (point π o (deep D R P i))

theorem base_sum (o:Oriented A f) (π:A→+*ZMod N) (R:Reps A N r)
    (P:Split A r) (ιc:AA→+*ℂ) (M:Model) (m:ℚ) (w:ℤ) :
    ∑i,pay ιc M m w o π R P i=w • newTrace π o R P (read ιc M m) := by
  unfold pay layer newTrace _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.descend
  rw [←Finset.smul_sum,Fintype.sum_prod_type]
  apply congrArg (w • ·)
  refine Finset.sum_congr rfl fun i _=>?_
  simp_rw [Hilbert.slice_ideal]
  exact Equiv.sum_comp unitsEquivNeZero
    (fun t:{x:ZMod r//x≠0}=>read ιc M m (point π o (P.sublat (R.rep i).val (some t.val))))

theorem entry {R:Reps A N r} (hm:m≠0) (hl:m≠1)
    (hρ:IsLocallyConstant ρ)
    (hs:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (M:Model) (w:ℤ) :
    Integral.Entry hm hl ρ (address L a) (pay ιc M m w o π R P)
      (w • newTrace π o R P (read ιc M m)) := by
  refine Integral.register hm hl ρ hρ _ _ (base_sum o π R P ιc M m w) ?_
  intro g
  obtain ⟨τ,hτ⟩:=hs g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change actHom m g.val (w • read ιc M m (point π o (layer R P i))) =
    w • read ιc M m (point π o (layer R P (τ i)))
  rw [map_zsmul]
  exact congrArg (w • ·) (move_value M m (g:=g.val)
    (P:=point π o (layer R P i)) (Q:=point π o (layer R P (τ i))) (hτ i).2)

def both (n:ℕ) (b:cutGroup χ→*Multiplicative ℤ_[2])
    (ρ:cutGroup χ→*Multiplicative (ZMod (2^h))) :
    cutGroup χ→*Multiplicative (ZMod (2^n) × ZMod (2^h)) where
  toFun g:=Multiplicative.ofAdd (red n (b g).toAdd,(ρ g).toAdd)
  map_one':=by rw [map_one b,map_one ρ];change Multiplicative.ofAdd (red n 0,(0:ZMod (2^h)))=1;rw [map_zero];rfl
  map_mul' g t:=by
    rw [map_mul b,map_mul ρ]
    change Multiplicative.ofAdd (red n ((b g).toAdd+(b t).toAdd),_)=_
    rw [map_add]
    rfl

theorem both_lc (n:ℕ) (hb:Continuous b) (hρ:IsLocallyConstant ρ) :
    IsLocallyConstant (both n b ρ) := by
  have hy : IsLocallyConstant (ReciprocalSums.OnePlace.shave n ∘ b) :=
    fun s=>((ReciprocalSums.OnePlace.shave_cont n).comp hb).isOpen_preimage s (isOpen_discrete _)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hy g,
    (IsLocallyConstant.iff_eventually_eq _).mp hρ g] with x hx hx'
  change red n (b x).toAdd = red n (b g).toAdd at hx
  change Multiplicative.ofAdd (red n (b x).toAdd,(ρ x).toAdd)=
    Multiplicative.ofAdd (red n (b g).toAdd,(ρ g).toAdd)
  rw [hx,hx']

theorem high_entry (hm:m≠0) (hl:m≠1) (hb:Continuous b) (hρ:IsLocallyConstant ρ)
    (D:Fibre e o n) (hs:∀g,Locked o π R P ιc D L a z g (b g).toAdd (ρ g).toAdd)
    (M:Model) (w:ℤ) :
    Integral.Entry hm hl (both n b ρ) (coord₂ L a z)
      (raised ιc M m w o π R P D)
      (w • ∑i:Disk A n, Hilbert.descending o π P ιc M m (D.orbit (R.rep i.1).val i.2)) := by
  refine Integral.register hm hl _ (both_lc n hb hρ) _ _ ?_ ?_
  · unfold raised deep
    rw [←Finset.smul_sum,Fintype.sum_prod_type]
    apply congrArg (w • ·)
    refine Finset.sum_congr rfl fun i _=>?_
    exact Equiv.sum_comp unitsEquivNeZero
      (fun t:{x:ZMod r//x≠0}=>read ιc M m (point π o
        (Hilbert.slice P (D.orbit (R.rep i.1).val i.2) (some t.val))))
  intro g
  obtain ⟨τ,hτ⟩:=hs g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change actHom m g.val (w • read ιc M m (point π o (deep D R P i))) =
    w • read ιc M m (point π o (deep D R P (τ i)))
  rw [map_zsmul]
  exact congrArg (w • ·) (move_value M m (g:=g.val)
    (P:=point π o (deep D R P i)) (Q:=point π o (deep D R P (τ i))) (hτ i).2)

/-- Augment only the tame variable, before taking any dyadic Fourier component. -/
theorem tame_sum (o:Oriented A f) (π:A→+*ZMod N) (R:Reps A N q)
    (P:Split A r) (ιc:AA→+*ℂ) (M:Model) (m:ℚ) (w:ℤ) (D:Fibre e o n)
    (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))) (a:ClassGroup A→ZMod (2^h))
    (z:ClassGroup A→ℤ_[2]) (y:ZMod (2^n)) :
    ∑s:ZMod (2^h), Integral.pile (coord₂ L a z) (raised ιc M m w o π R P D) (y,s) =
    w • Integral.pile (fun i:Disk A n=>coord z i) (fun i:Disk A n=>
      Hilbert.descending o π P ιc M m (D.orbit (R.rep i.1).val i.2)) y := by
  unfold Integral.pile
  rw [Finset.sum_comm,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases h₁:coord z i=y
  · rw [ite_eq_left h₁]
    simp only [coord₂,Prod.mk.injEq,h₁,true_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    unfold raised deep
    rw [←Finset.smul_sum]
    exact congrArg (w • ·) (Equiv.sum_comp unitsEquivNeZero
      (fun t:{x:ZMod r//x≠0}=>read ιc M m (point π o
        (Hilbert.slice P (D.orbit (R.rep i.1).val i.2) (some t.val)))))
  simp [coord₂,h₁]

end Angle
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
