import ReciprocalSums.LocalRamification.RamSigned
import ReciprocalSums.Descent.TateModules.TateFibre

/- RamWindow -/
/-! Simultaneous Amice interpolation on a finite set of consecutive
dyadic shells and the ordinary centre. The additive characters used for
all shells, all fibres and all target accuracies form one tower. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire
open IsUltrametricDist Filter
open scoped Classical Topology
local notation "K₂" => ℂ_[2]
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay

structure Coherent where
  root : ℕ→K₂
  start : root 0= -1
  nextSq : ∀n,root (n+1)^2=root n

namespace Coherent

theorem exists_coherent : Nonempty Coherent := by
  choose f hf using fun x:K₂=>IsAlgClosed.exists_pow_nat_eq x (by decide:(0:ℕ)<2)
  refine ⟨⟨fun n=>f^[n] (-1), rfl,fun n=>?_⟩⟩
  rw [Function.iterate_succ_apply',hf]

variable (H:Coherent) {a b n d k:ℕ}

theorem primitive (n:ℕ) : IsPrimitiveRoot (H.root n) (2^(n+1):ℕ) := by
  have h : H.root n^(2^n:ℕ)= -1 := by
    induction n with
    | zero => rw [H.start,pow_zero,pow_one]
    | succ n ih => rw [pow_succ',pow_mul,H.nextSq,ih]
  have hp:H.root n^(2^(n+1):ℕ)=1:=by rw [pow_succ,pow_mul,h];norm_num
  obtain ⟨j,hj,he⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hp)
  have hj':j=n+1:=by
    by_contra hf
    have hh : H.root n^(2^n:ℕ)=1:=orderOf_dvd_iff_pow_eq_one.mp (by
      rw [he];exact pow_dvd_pow _ (by omega))
    rw [h] at hh;norm_num at hh
  rw [←show orderOf (H.root n)=2^(n+1) by rw [he,hj']]
  exact IsPrimitiveRoot.orderOf _

def ψ (n:ℕ) : AddChar (R n) K₂ :=
  AddChar.zmodChar _ (H.primitive (n+1)).pow_eq_one

theorem character (n:ℕ) : (H.ψ n).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root _ (H.primitive (n+1))

theorem compatible (ha:a≤b) :
    RootAt (b+2) (a+2) (H.root (b+1))=H.root (a+1) := by
  induction b,ha using Nat.le_induction with
  | base => simp [RootAt]
  | succ i hi ih =>
    unfold RootAt at *
    rw [show i+1+2-(a+2)=i+2-(a+2)+1 by omega,pow_succ',pow_mul,H.nextSq,ih]

abbrev Slot (a b:ℕ) := Option ((d:Fin (b+1)) × U (a+d.val))

def grid (a b:ℕ) : Grid (Slot a b) where
  top:=a+b+2
  ζ:=H.root (a+b+1)
  prim:=H.primitive (a+b+1)
  atLevel
    | none => 0
    | some v => a+v.1.val+2
  cap:=by
    intro x
    cases x with
    | none => exact Nat.zero_le _
    | some v => change a+v.1.val+2≤a+b+2;omega
  turn
    | none => 1
    | some v => Tate.lift v.2
  base:=none

theorem fits {N:ℕ} (ha:admissible N (a+2)) (b:ℕ) : GridFits N (H.grid a b) := by
  refine ⟨rfl,rfl,?_⟩
  rintro (_|⟨d,u⟩)
  · exact Or.inl rfl
  refine Or.inr (fun j hj=>?_)
  have h:=(ha.resolve_left (by omega)) j hj
  change j<a+d.val+2
  omega

theorem base_arg (a b:ℕ) : (H.grid a b).arg none=0 := by
  change (H.root (a+b+1)^(2^(a+b+2-0):ℕ))^((H.grid a b).expo none) -1=0
  rw [Nat.sub_zero,(H.primitive (a+b+1)).pow_eq_one,one_pow,sub_self]

theorem slot_arg (hd:d≤b) (u:U (a+d)) :
    (H.grid a b).arg (some ⟨⟨d,Nat.lt_succ_of_le hd⟩,u⟩)=H.ψ (a+d) u-1 := by
  change RootAt (a+b+2) (a+d+2) (H.root (a+b+1)) ^
    (red (a+d+2) (Tate.lift u).val).val-1=_
  have hv:red (a+d+2) (Tate.lift u).val=(u:R (a+d)):=congrArg Units.val (Tate.lift_spec u)
  rw [H.compatible (Nat.add_le_add_left hd _),hv]
  have he:H.ψ (a+d) (u:R (a+d))=H.root (a+d+1)^(u:R (a+d)).val:=by
    have hq:=AddChar.zmodChar_apply' (H.primitive (a+d+1)).pow_eq_one (u:R (a+d)).val
    rw [ZMod.natCast_zmod_val] at hq
    exact hq
  rw [he]

local notation "r" => ((1:ℝ)/2)

theorem approximate {Y:Slot a b→K₂} (h:Y∈(H.grid a b).row) (k:ℕ) :
    ∃W:Wave, ‖W.evalAt 0 1-Y none‖≤r^k ∧
      ∀d:ℕ,∀hd:d≤b,∀u:U (a+d),
        ‖W.evalAt (-(↑(a+d+2):ℤ)) (H.ψ (a+d) u)
          -Y (some ⟨⟨d,Nat.lt_succ_of_le hd⟩,u⟩)‖ ≤ r^k := by
  let s:=H.grid a b
  have hh:Y∈closure (intPoly.map (draw s.clock s.arg):Set (Slot a b→K₂)):=h
  obtain ⟨y,⟨P,hP,rfl⟩,hy⟩:=Metric.mem_closure_iff.mp hh (r^k) (by positivity)
  rw [dist_comm,dist_eq_norm] at hy
  obtain ⟨W,hw⟩:=Wave.exists_wave hP
  have ht (v:Slot a b):‖ev (s.clock v) (s.arg v) P-Y v‖≤r^k :=
    (norm_le_pi_norm (draw s.clock s.arg P-Y) v).trans hy.le
  refine ⟨W,?_,fun d hd u=>?_⟩
  · rw [hw,sub_self,←H.base_arg a b]
    exact ht none
  rw [hw,←H.slot_arg hd u]
  exact ht (some ⟨⟨d,Nat.lt_succ_of_le hd⟩,u⟩)

private theorem norm_char (θ:AddChar (ZMod (2^n)) K₂) (x:ZMod (2^n)) : ‖θ x‖=1 := by
  have he : (θ x)^(2^n:ℕ)=1 := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,AddChar.map_zero_eq_one]
  have hv:=congrArg (fun z:K₂=>‖z‖) he
  rw [norm_pow,norm_one] at hv
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    (by positivity : (2:ℕ)^n≠0)).mp (hv.trans (one_pow _).symm)

def Tracks := (n:ℕ)→U n→K₂

def sample (a b:ℕ) (c:K₂) (Y:Tracks) : Slot a b → K₂
  | none => c
  | some ⟨d,v⟩ => Y (a+d.val) v

def moment (Y:Tracks) (n:ℕ) (θ:AddChar (ZMod (2^n)) K₂) :=
   ∑ w:U n, Tate.char θ w * Y n w

def Agrees (Y:Tracks) (c:K₂) (a b k:ℕ) (W:Wave) : Prop :=
  ‖c-∑ j∈W.odd,W.a j 0‖≤r^k ∧
  ∀d:ℕ,d≤b → ∀ θ:AddChar (ZMod (2^(a+d))) K₂,θ.IsPrimitive →
    ‖moment Y (a+d) θ-Tate.kernel θ (H.ψ (a+d)) 1 *
      W.readOdd (-(↑(a+d+2):ℤ)) θ‖ ≤ r^k

theorem simultaneous_moments {c:K₂} {Y:Tracks} (ha:0<a)
    (hs:∀b:ℕ,sample a b c Y∈(H.grid a b).row)
    (hr:∀n:ℕ,a≤n→∀w:U n,Y n (flip n*w)= -Y n w) (b k:ℕ) :
    ∃W:Wave,H.Agrees Y c a b k W := by
  let l:=max b k
  let m:=a+l+2+(k+1)
  obtain ⟨W,hW,hv⟩:=H.approximate (hs l) m
  have hle : k ≤ m := by unfold m;omega
  have ha₀:=pow_le_pow_of_le_one (by norm_num : 0≤r) (by norm_num) hle
  have hc:‖c-W.evalAt 0 1‖≤r^k := by rw [norm_sub_rev];exact hW.trans ha₀
  refine ⟨W,?_,?_⟩
  · rw [←sub_add_sub_cancel c (W.evalAt 0 1)]
    apply add_norm_le hc
    apply Wave.odd_center W a
    intro d hd
    refine ⟨-(↑(a+d+2):ℤ),H.ψ (a+d),H.character _,fun w=>?_⟩
    have h₁ : d≤l:=by unfold l;omega
    have h₀:=hv d h₁ w
    have h₂:=hv d h₁ (flip (a+d)*w)
    dsimp only [sample] at h₀ h₂
    rw [hr _ (by omega) w] at h₂
    have h₃:=add_norm_le h₀ h₂
    rw [sub_neg_eq_add,add_comm (W.evalAt _ (H.ψ _ (↑(flip (a+d)*w):R (a+d)))) (Y (a+d) w),
      ←add_assoc,sub_add_cancel] at h₃
    rw [←pow_add]
    exact h₃.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold m;omega))
  intro d hd θ ht
  have hd' : d≤l:=by unfold l;omega
  rw [←Wave.angular θ _ W _ (by omega) ht,moment,←Finset.sum_sub_distrib]
  apply Wave.small_sum (by positivity)
  intro w
  rw [←mul_sub,norm_mul,Tate.char,norm_char,one_mul,norm_sub_rev]
  exact (hv d hd' w).trans ha₀

end Coherent
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire
end

/- ReciprocalSums.LocalRamification.RamTransform -/
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
open Tube Tube.WireLog WeierstrassCurve
variable {A:Type} [CommRing A] {N p n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}
    {m δ:ℚ} {M:Model} {z:ℍ} {Ξ:ℂ→+Points (m:ℂ)} {c:ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}

open ReciprocalSums.EllipticCurves.TateImage
open Wire.Coherent

def phases (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N) (L:AddSubgroup A)
    (ιc:AA→+*ℂ) (M:Model) (u:ℤ_[2]ˣ) (g:ℤ_[2]ˣ→cutGroup χ) (G:Geom m→+K₂) : Tracks :=
  fun n w=>G (act m (g (Tate.lift w)).val (track o e π π' L ιc M m u (n+2)))

/-- One threshold before any CM order. A single integral Amice polynomial
for as many actual adjacent layers and as many digits as demanded. The
same polynomial gives the correct mass at the unrotated ordinary centre.
All finite tame weights, if desired, are external to this assertion. -/
theorem amice_tracks {K:ℕ} {ε:ℚ} [NeZero N]
    (sm:Sample K ε m) (hN:1<N) (h4:4∣N) (support:supports m N)
    {Λ:PeriodPair} {α β:ℂ} (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark Λ α β)
    (he:WP.lam Λ α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match E M m δ N) (hp:Param M m hN 0 Ξ c) :
    ∃ B:ℕ,∀{A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
      [CharZero A] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
      [Module.Finite ℤ A] {p:ℕ} [Fact p.Prime] {f:Form p N}
      {π π':A→+*ZMod N} {L:AddSubgroup A} (o:Oriented A f) (S:DyadicAt p π)
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {χ:Quad ℚ} {G:Geom m→+K₂}
      {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {g:ℤ_[2]ˣ→cutGroup χ},
      B<p → p%8=7 → ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ →
      (∀a,σ (o.i a)=incl (S.e a)) → (∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1) →
      g 1=1 → (∀w,Rotor ρ w (g w)) → Ray.Calibrated (σ.comp ιc) δ G →
      Reverse o π π' → OddSpan L → covered π L →
      ∀u:ℤ_[2]ˣ,∀H:Coherent,∀a:ℕ,0<a→admissible N (a+2) →
      ∀b l:ℕ,∃W:Wave, H.Agrees (phases o S.e π π' L ιc M u g G)
        (G (track o S.e π π' L ιc M m u 0)) a b l W := by
  obtain ⟨B₁,h₁⟩:=integral_tracks sm hN support E he hd hδ h hp
  obtain ⟨B₂,h₂⟩:=avoid hN hd h
  refine ⟨max B₁ B₂,?_⟩
  intro A _ _ _ _ _ _ _ p _ f π π' L o S σ ιc χ G k _ _ ρ g
    hb h7 hχ hσ hρ h1 hg hc hr hl hcov u H a ha ha' b l
  have hw : AwayXYZ M N p := h₂ p (by omega) (Fact.out : p.Prime)
  let Y:=phases o S.e π π' L ιc M u g G
  let C:=G (track o S.e π π' L ιc M m u 0)
  refine H.simultaneous_moments (Y:=Y) (c:=C) ha ?_ ?_ b l
  · intro t
    have hx:=(h₁ o S (by omega) h7 hχ hσ hρ h1 hg hc hr hl hcov u (H.grid a t) (H.fits ha' t)).1
    convert hx using 1
    funext v
    rcases v with _|⟨d,v⟩
    · change C=G (act m (g 1).val (track o S.e π π' L ιc M m u 0))
      rw [h1]
      exact congrArg G (ReciprocalSums.Selmer.act_one (m:=m) (track o S.e π π' L ιc M m u 0)).symm
    rfl
  intro i hi w
  have hv:admissible N (i+2):=by
    refine Or.inr (fun j hj=>?_ )
    have ht:=(ha'.resolve_left (by omega)) j hj
    omega
  have hf:redU (i+2) (Tate.lift (flip i*w))=flip i*redU (i+2) (Tate.lift w):=by
    rw [Tate.lift_spec,Tate.lift_spec]
  have ht:=flip_track S hr hN h4 sm.gates.1.ne' sm.gates.2.1.ne hp hw h7 hχ hσ hρ
    hl hcov u hv (hg _) (hg _) hf
  exact (congrArg G ht).trans (map_neg G _)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
end
