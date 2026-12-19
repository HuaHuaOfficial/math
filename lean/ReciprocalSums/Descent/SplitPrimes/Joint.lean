import ReciprocalSums.Descent.SplitPrimes.Address
import ReciprocalSums.CMForms.CMSplitRow

/-! One tame coordinate for all heights. The same g acts on the conductor-r
row and simultaneously on both labels in every conductor-2^k r row.
There is no assumption that a displacement chosen by the geometric argument
is additive, consistent in height, or continuous. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

variable {r h:ℕ} [Fact r.Prime]

theorem discrete (hd:2^h∣r-1) :
    ∃L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h)),Function.Surjective (lg L) := by
  obtain ⟨y,hy⟩:=IsCyclic.exists_generator (α:=(ZMod r)ˣ)
  have hy' : ∀t:(ZMod r)ˣ, ∃i:ℤ,y^i=t :=hy
  choose k hk using hy'
  have hm:(2^h:ℕ)∣orderOf y := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hy,Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out:r.Prime)]
    exact hd
  have ht (t:(ZMod r)ˣ) (i:ℤ) (he:y^i=t) :
      (k t:ZMod (2^h))=(i:ZMod (2^h)) := by
    rw [ZMod.intCast_eq_intCast_iff]
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hm)
      (zpow_eq_zpow_iff_modEq.mp ((hk t).trans he.symm))
  let L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h)) :=
    {toFun:=fun t=>Multiplicative.ofAdd (k t:ZMod (2^h))
     map_one':=by
       have e:=ht 1 0 (zpow_zero y)
       rw [Int.cast_zero] at e
       exact congrArg Multiplicative.ofAdd e
     map_mul':=fun t u=>by
       have e:=ht (t*u) (k t+k u) (by rw [zpow_add,hk,hk])
       rw [Int.cast_add] at e
       exact congrArg Multiplicative.ofAdd e}
  refine ⟨L,fun s=>⟨y^(s.val:ℤ),?_⟩⟩
  exact (ht _ _ rfl).trans (by simp)

def skew {B:Type} (σ:Equiv.Perm B) (v:B→(ZMod r)ˣ) : Equiv.Perm (B×(ZMod r)ˣ) where
  toFun z := (σ z.1,v z.1*z.2)
  invFun z := (σ.symm z.1,(v (σ.symm z.1))⁻¹*z.2)
  left_inv z := by simp
  right_inv z := by simp

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
   {p N n q:ℕ} {f:Form p N} {o:Oriented A f} {π:A→+*ZMod N} {P:Split A r} {R:Reps A N q}
   {χ:Quad ℚ} {ιc:AA→+*ℂ} {e:A→+*ℤ_[2]} {g:cutGroup χ}
   {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
   {z:ClassGroup A→ℤ_[2]} {j:ClassGroup A} {w:ClassGroup A→(ZMod r)ˣ} {d:(ZMod r)ˣ}

def address (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))) (a:ClassGroup A→ZMod (2^h))
    (z:Pair A r) := addr L a z.1 z.2

def deep (D:Fibre e o n) (R:Reps A N q) (P:Split A r) (x:Disk A n×(ZMod r)ˣ) :=
  Hilbert.slice P (D.orbit (R.rep x.1.1).val x.1.2) (some x.2.val)

def coord₂ (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))) (a:ClassGroup A→ZMod (2^h))
    (z:ClassGroup A→ℤ_[2]) (x:Disk A n×(ZMod r)ˣ) :=
  (coord z x.1,addr L a x.1.1 x.2)

def Locked (o:Oriented A f) (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r)
    (ιc:AA→+*ℂ) {n:ℕ} (D:Fibre e o n)
    (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))) (a:ClassGroup A→ZMod (2^h))
    (z:ClassGroup A→ℤ_[2]) (g:cutGroup χ) (b:ℤ_[2]) (s:ZMod (2^h)) :=
  ∃ τ:Equiv.Perm (Disk A n×(ZMod r)ˣ),∀x,
    coord₂ L a z (τ x)=coord₂ L a z x+(red n b,s) ∧
    g.val.toRingHom ∘ liftJ ιc (point π o (deep D R P x))=
      liftJ ιc (point π o (deep D R P (τ x)))

theorem step (he:Odd (Fintype.card (ClassGroup A)))
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (ha:Based P R L a)
    (hw:∀i, PrincipalTest.Shift P ((R.rep j).val*(R.rep i).val) (R.rep (j*i)).val (w i))
    (hd:∀i, PrincipalTest.Double ιc o π P g.val (w i*d) (R.rep i).val.toAddSubgroup
      (R.rep (j*i)).val.toAddSubgroup) :
    Step (fibres o π R P ιc) (address L a) g (addr L a j d) := by
  refine ⟨skew (Equiv.mulLeft j) (fun i=>w i*d),?_⟩
  rintro ⟨i,t⟩
  obtain ⟨x,y,hxy,hxl,hxr,hyl,hyr,h₀⟩:=hw i
  exact ⟨turn he hu ha hxy hxl hxr hyl hyr h₀ d t,(hd i).jj.2 t.val⟩

variable [Fact p.Prime] [NeZero N] [Ring.HasFiniteQuotients A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem synchronized (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Split A r)
    (R:Reps A N q) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (hz:Labels (e:=S.e) (o:=o) R z)
    (he:Odd (Fintype.card (ClassGroup A))) (ha:Based P R L a)
    {b:cutGroup χ→ℤ_[2]} (hb:∀g,Ray.Law ιc o S.e π R z g (b g)) :
    ∃ρ:cutGroup χ→*Multiplicative (ZMod (2^h)),IsLocallyConstant ρ ∧
      (∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd) ∧
      ∀ (n:ℕ) (D:Fibre S.e o n) g,Locked o π R P ιc D L a z g (b g) (ρ g).toAdd := by
  have hx:=separated o S ho hχ hu hr P ιc
  have hs (g:cutGroup χ) : ∃s,Step (fibres o π R P ιc) (address L a) g s := by
    obtain ⟨j,_,d,w,hw,hD,_⟩:=PrincipalTest.shift_all o S ho hχ ιc 0 P R hd hu hr hz g
    exact ⟨_,step he hu ha hw hD⟩
  obtain ⟨ρ,hρ,ht⟩:=law hx hs
  refine ⟨ρ,hρ,ht,?_⟩
  intro n D g
  obtain ⟨j,B,d,w,hw,hD,h⟩:=PrincipalTest.shift_all o S ho hχ ιc n P R hd hu hr hz g
  obtain ⟨σ,hσ⟩:=h n le_rfl D
  have ht' := (ht g).identify hx (step he hu ha hw hD) (1,1) rfl
  have hb' : red n (b g)=red n B := by
    obtain ⟨τ,hτ⟩:=hb g n D
    let i:Disk A n:=(1,1)
    have hh:=Distinguish.label S ho hd hu ιc D R hz (τ i) (σ i)
      ((congrFun (hτ i).2 0).symm.trans (congrFun (hσ i).2.2.jj.1 0))
    rw [(hτ i).1,(hσ i).2.1] at hh
    exact add_left_cancel hh
  rw [ht']
  refine ⟨skew σ (fun i=>w i.1*d),?_⟩
  rintro ⟨i,t⟩
  obtain ⟨h₁,h₂,h₃⟩:=hσ i
  refine ⟨Prod.ext ?_ ?_,h₃.jj.2 t.val⟩
  · change coord z (σ i)=coord z i+red n (b g)
    rw [h₂,hb']
  change addr L a (σ i).1 (w i.1*d*t)=addr L a i.1 t+addr L a j d
  rw [h₁]
  obtain ⟨x,y,hxy,hxl,hxr,hyl,hyr,h₀⟩:=hw i.1
  exact turn he hu ha hxy hxl hxr hyl hyr h₀ d t

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
