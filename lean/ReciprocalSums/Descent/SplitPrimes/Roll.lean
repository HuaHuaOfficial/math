import ReciprocalSums.Descent.SplitPrimes.Cycle
import ReciprocalSums.CMForms.CMVerticalTurn

/-! Preparation of a single vertical relative trace. The integer annihilating
the old ideals is chosen prime to r, without imposing any additional
condition on the selected representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
open Tate Velu UpperHalfPlane Filter Return Return.Landing QSeries
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] {p N n q r k:ℕ} [Fact r.Prime]
    {f:Form p N} {o:Oriented A f} {π:A→+*ZMod N} {e:A→+*ℤ_[2]}
    {R:Reps A N q} {m:ℚ} {M:Model} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {D:Fibre e o n} {H:AddSubgroup A} {hN:1<N} {χ:Quad ℚ}
    {P:Split A r}

omit [Fintype (ClassGroup A)] [CharZero A] in
theorem coprime_scalar (I:(Ideal A)⁰) (hi:Clean I.val r) :
    ∃k:ℕ,0<k ∧ r.Coprime k ∧ (k:A)∈I.val := by
  have h:∃k:ℕ,0<k ∧ (k:A)∈I.val :=
    ⟨_,Ideal.absNorm_pos_of_nonZeroDivisors I,Ideal.absNorm_mem _⟩
  obtain ⟨hk,hk'⟩ := Nat.find_spec h
  refine ⟨_,hk,(Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mpr ?_,hk'⟩
  rintro ⟨t,ht⟩
  have h₀:0<t := by
    by_contra! he
    rw [show t=0 by omega,mul_zero] at ht
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := hi.exists
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
  have ha : (t:A)∈I.val := by
    rw [ht,Nat.cast_mul] at hk'
    convert I.val.add_mem (I.val.mul_mem_left (t:A) hx) (I.val.mul_mem_right a hk') using 1
    linear_combination -(t:A)*hxy
  have ht' := Nat.find_min' h ⟨h₀,ha⟩
  exact (not_le_of_gt (show t < Nat.find h by
    rw [ht];simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Fact.out:r.Prime).one_lt h₀)) ht'

theorem same_scalar [NeZero N] (R:Reps A N q) (hr:2<r) (hc:r.Coprime N)
    (hi:∀i,Clean (R.rep i).val r) (n:ℕ) :
    ∃k:ℕ,0<k ∧ N∣k ∧ ¬r∣k ∧
      (∀i x,(k:A)*x∈(R.rep i).val) ∧
      (∀(D:Fibre e o n) (i:Disk A n) (x:A),(k:A)*x∈D.orbit (R.rep i.1).val i.2) := by
  choose v hv hv' h using fun i=>coprime_scalar (R.rep i) (hi i)
  let t:=N*∏i,v i
  have h₀ : 0<t := Nat.mul_pos (NeZero.pos _) (Finset.prod_pos fun i _=>hv _)
  have ht : r.Coprime t := hc.mul_right (Nat.coprime_prod_right_iff.mpr (fun i _=>hv' i))
  have ha : r.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hr)
  refine ⟨2^(n+2)*t,Nat.mul_pos (by positivity) h₀,
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _,
    (Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mp
      ((ha.pow_right (n+2)).mul_right ht),?_⟩
  have hm (i:ClassGroup A) : (t:A)∈(R.rep i).val := by
    obtain ⟨w,hw⟩ : v i∣t := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem v (Finset.mem_univ i)) _
    rw [hw,Nat.cast_mul]
    exact (R.rep i).val.mul_mem_right _ (h i)
  constructor
  · intro i x
    rw [Nat.cast_mul,mul_assoc]
    exact (R.rep i).val.mul_mem_left _ ((R.rep i).val.mul_mem_right _ (hm i))
  intro D i x
  rw [Nat.cast_mul,mul_assoc]
  exact D.conductor_mem ((R.rep i.1).val.mul_mem_right x (hm i.1)) i.2

theorem turn_generator (r:ℕ) [Fact r.Prime] :
    ∃ y:(ZMod r)ˣ, ∃ E:Fin (r-1)≃{x:ZMod r//x≠0},
    ∀i,(E i).val=(y:ZMod r)^i.val := by
  obtain ⟨y,hy⟩:=IsCyclic.exists_generator (α:=(ZMod r)ˣ)
  have ho:orderOf y=r-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hy,Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out:r.Prime)]
  let f:Fin (r-1)→{x:ZMod r//x≠0} := fun i=>⟨(y:ZMod r)^i.val,pow_ne_zero _ y.ne_zero⟩
  have hf:Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    constructor
    · intro i j hij
      have he:y^i.val=y^j.val := by
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val]
        exact congrArg Subtype.val hij
      exact Fin.ext (pow_injOn_Iio_orderOf
        (show i.val < orderOf y by rw [ho];exact i.isLt)
        (show j.val < orderOf y by rw [ho];exact j.isLt) he)
    rw [Nat.card_fin,←Nat.card_congr unitsEquivNeZero,Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out:r.Prime)]
  exact ⟨y,Equiv.ofBijective f hf,fun i=>rfl⟩

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [CharZero A] in
theorem cycle_of_turn {g:cutGroup χ} {y:(ZMod r)ˣ}
    (E:Fin (r-1)≃{x:ZMod r//x≠0}) (he:∀i,(E i).val=(y:ZMod r)^i.val)
    (ht:∀t:ZMod r, act m g.val (read ιc M m (point π o (slice P H (some t))))=
      read ιc M m (point π o (slice P H (some ((y:ZMod r)*t))))) :
    (∑i∈Finset.range (r-1),act m (g.val^i) (read ιc M m (point π o (slice P H (some 1))))) =
      descending o π P ιc M m H := by
  let Y:=fun t:ZMod r=>read ιc M m (point π o (slice P H (some t)))
  have hp (i:ℕ) : act m (g.val^i) (Y 1)=Y ((y:ZMod r)^i) := by
    induction i with
    | zero => rw [pow_zero,pow_zero,act_one]
    | succ i ih =>
      rw [pow_succ',pow_succ',act_mul,ih]
      exact ht _
  rw [←Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (Equiv.sum_comp E (fun t=>Y t.val))
  exact Finset.sum_congr rfl (fun i _=>by rw [he i];exact hp i.val)

variable [NeZero N] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fact p.Prime]
    {S:DyadicAt p π}

def stem (o:Oriented A f) (π:A→+*ZMod N) (P:Split A r)
    (ιc:AA→+*ℂ) (M:Model) (m:ℚ) (H:AddSubgroup A) : Geom m :=
  read ιc M m (point π o (slice P H (some 1)))

def roll (m:ℚ) (r:ℕ) (g:cutGroup χ) (Y:Geom m) : Geom m :=
  ∑i∈Finset.range (r-1),act m (g.val^i) Y

def Genuine (o:Oriented A f) (π:A→+*ZMod N) (P:Split A r)
    (ιc:AA→+*ℂ) (g:cutGroup χ) (H:AddSubgroup A) :=
  ∀(M:Model) (m:ℚ),
    act m g.val (read ιc M m (point π o H))=read ιc M m (point π o H) ∧
    act m (g.val^(r-1)) (stem o π P ιc M m H)=stem o π P ιc M m H ∧
    roll m r g (stem o π P ιc M m H)=descending o π P ιc M m H

theorem rows (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (ιc:AA→+*ℂ) (R:Reps A N q) (P:Split A r) (hr:2<r) (hc:r.Coprime N)
    (hi:∀i,Clean (R.rep i).val r) (n:ℕ) :
    ∃g:cutGroup χ,
      (∀i,Genuine o π P ιc g (R.rep i).val.toAddSubgroup) ∧
      (∀(D:Fibre S.e o n) (i:Disk A n),Genuine o π P ιc g (D.orbit (R.rep i.1).val i.2)) := by
  obtain ⟨k,hk,hn,hr',hI,hD⟩ := same_scalar (o:=o) (e:=S.e) R hr hc hi n
  obtain ⟨y,E,he⟩:=turn_generator r
  obtain ⟨g,hg⟩ := PrincipalTest.turn_all o S ho hχ ιc P hk hn hr' y
  have h (H:AddSubgroup A) (hH:∀x:A,(k:A)*x∈H) : Genuine o π P ιc g H := by
    intro M m
    obtain ⟨h₀,h₁⟩:=hg H hH M m
    refine ⟨h₀,?_,cycle_of_turn E he h₁⟩
    let Y:=fun t:ZMod r=>read ιc M m (point π o (slice P H (some t)))
    have hp (i:ℕ) : act m (g.val^i) (Y 1)=Y ((y:ZMod r)^i) := by
      induction i with
      | zero => rw [pow_zero,pow_zero,act_one]
      | succ i ih =>
        rw [pow_succ',pow_succ',act_mul,ih]
        exact h₁ _
    have hy : (y:ZMod r)^(r-1) = 1 := by
      have hy' : y^Nat.card ((ZMod r)ˣ) = 1 := pow_card_eq_one'
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out:r.Prime)] at hy'
      rw [←Units.val_pow_eq_pow_val,hy',Units.val_one]
    change act m (g.val^(r-1)) (Y 1)=Y 1
    rw [hp,hy]
  exact ⟨g,fun i=>h _ (hI i),fun D i=>h _ (hD D i)⟩

theorem orbit_read (ho:p%8=7) (hd:2∣N) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N) (h₂:2<r)
    {a:ClassGroup A→ℤ_[2]} {t:ℤ_[2]} {D:Fibre S.e o n}
    (T:Ray.Siblings D R a P t) (hi:∀i,Clean (R.rep i).val r) :
    ∃g:cutGroup χ,∀i:Disk A n,
      let H:=D.orbit (R.rep i.1).val i.2
      let Y:=stem o π P ιc M m H
      act m g.val (read ιc M m (point π o H))=read ιc M m (point π o H) ∧
      act m (g.val^(r-1)) Y=Y ∧ roll m r g Y=T.trace (read ιc M m ∘ D.genuine π R) i := by
  obtain ⟨g,_,h⟩ := rows o S ho hχ ιc R P h₂ hc hi n
  refine ⟨g,fun i=>?_⟩
  obtain ⟨h₁,h₂',h₃⟩ := h D i M m
  exact ⟨h₁,h₂',h₃.trans (disk_eigen ho hd hχ hm hl hp hs ιc hb hc h₂ T i (hi _))⟩

theorem galois_old (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hm:m≠0) (hl:m≠1)
    (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N) (h₂:2<r)
    (R:Reps A N r) (P:Split A r) :
    ∃g:cutGroup χ,
      (∀i,Genuine o π P ιc g (R.rep i).val.toAddSubgroup) ∧
      roll m r g (∑i,stem o π P ιc M m (R.rep i).val.toAddSubgroup)=
        (pointTrace m r-2) • oldTrace π o R (read ιc M m) := by
  obtain ⟨g,hg,_⟩ := rows o S ho hχ ιc R P h₂ hc R.hq 0
  refine ⟨g,hg,?_⟩
  rw [←old_eigen o S ho hχ hm hl hp hs ιc hb hc R P]
  unfold roll newTrace
  simp_rw [show ∀a:Γ ℚ, act m a = ⇑(actHom m a) from fun _=>rfl,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>?_
  have hh:=(hg i M m).2.2
  simp_rw [descending,slice_ideal] at hh
  exact hh

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
