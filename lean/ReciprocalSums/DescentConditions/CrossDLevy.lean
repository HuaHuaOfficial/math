import ReciprocalSums.DescentConditions.CrossDTwin
import ReciprocalSums.PrincipalSeries.Price

/-! Old factors in a single horizontal prime at the actual Euler series. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.DescentCohomology.Braid (roll)
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves ReciprocalSums.Primary
open scoped Classical
local notation "O" => ℤ_[2]
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:Oˣ) {k:ℕ}
    (φ:PowerSeries (Store n)→+*L.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g)
    {χ:Quad ℚ} {r:ℕ→ℕ} {U₀:Ultrafilter ℕ} {q:ℕ} [Fact q.Prime]

theorem local_map_three {R A:Type} [CommRing R] [CommRing A] (f:R→+*A)
    (α β:ℚ) (x:R):f (ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β q x)=ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β q (f x):=by
  unfold ReciprocalSums.CrossPrime.Triad.Pulse.localEuler
  split
  · unfold ReciprocalSums.CrossPrime.Triad.Pulse.badEuler
    split
    · rw [map_one]
    · rw [map_sub,map_natCast,map_mul,map_intCast]
  · simp only [ReciprocalSums.CrossPrime.Triad.Pulse.goodEuler,map_add,map_sub,map_natCast,map_mul,map_intCast,map_pow]

theorem local_diff_three {R:Type} [CommRing R] (α β:ℚ) (q:ℕ) [Fact q.Prime]
    {x y t:R} (h:t∣x-y):
    t∣ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β q x-ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β q y:=by
  let J:Ideal R:=Ideal.span {t}
  let f:=Ideal.Quotient.mk J
  have hf (z:R):t∣z ↔ f z=0:=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  apply (hf _).mpr
  rw [map_sub,local_map_three,local_map_three]
  have he:=(hf _).mp h
  rw [map_sub,sub_eq_zero] at he
  rw [he,sub_self]

include hφ in
theorem tooth_euler_three (hk:0<k) (e:ℕ) (hh:Tendsto (fun j=>height (r j)) U₀ atTop)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (η:∀j,cutGroup χ→*Digit (height (r j)))
    (g:cutGroup χ) (α β:ℚ) (q:ℕ) [Fact q.Prime]:
    ∀ᶠ j in U₀,(2:L.space k)^e∣
      ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β q (L.unbeam u k (height (r j)) (roll θ (r j) (η j) u n g.val))-
      φ (wheel n (ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β q (toothLimit (ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse.oldTooth θ η U₀ n g)))):=by
  filter_upwards [L.tooth_clock u φ hφ hk e hh θ η g] with j hj
  rw [local_map_three,local_map_three]
  exact local_diff_three α β q hj

end ReciprocalSums.CrossPrime.Triad.Braid
end

/-! One limit for all old primes and both conjugate
branches. At every fixed height-one prime, a genuine product
divisibility pays the sum of the valuations and keeps each factor
nonzero. No nonvanishing is extrapolated from a finite-level value. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.DescentCohomology.Braid (roll)
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves ReciprocalSums.Primary
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Limit Finset
open scoped Classical
local notation "O" => ℤ_[2]

variable {S:Finset ℕ} {n k:ℕ} {p:ArithmeticFiber n}

theorem divisor_cost {R:Type} [CommRing R] [IsDomain R]
    {J:Type} [Fintype J] {p y:R} (hp:Prime p) (hy:y≠0)
    (hm:FiniteMultiplicity p y)
    (x:J→R) (hx:(∏j,x j)∣y):
    (∀j,x j≠0) ∧ ∑j,multiplicity p (x j) ≤ multiplicity p y:=by
  have hn:∀j,x j≠0:=fun j=>ne_zero_of_dvd_ne_zero hy
    ((dvd_prod_of_mem x (mem_univ j)).trans hx)
  refine ⟨hn,?_⟩
  have he:=emultiplicity_le_emultiplicity_of_dvd_right (a:=p) hx
  rw [Finset.emultiplicity_prod hp,hm.emultiplicity_eq_multiplicity] at he
  have ht (j:J):FiniteMultiplicity p (x j):=
    FiniteMultiplicity.of_dvd ((dvd_prod_of_mem x (mem_univ j)).trans hx) hm
  simp only [fun j=>(ht j).emultiplicity_eq_multiplicity] at he
  exact_mod_cast he

variable [hinst:∀j:S,Fact j.val.Prime]
    {χ:Quad ℚ} {r:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (η:∀j,cutGroup χ→*Digit (height (r j))) (d:GI)
    (x:S→GI) (f:∀j:S,Γ ℚ_[j.val])
    (hc:∀j:S,∀t:Bool,atVertex j.val (side d (x j) t) (f j)∈cutGroup χ)

def twinSeries (α β:ℚ) (n:ℕ) (U₀:Ultrafilter ℕ)
    (hc:∀j:S,∀t:Bool,atVertex j.val (side d (x j) t) (f j)∈cutGroup χ)
    (j:S) (t:Bool):PowerSeries (Store n):=
  wheel n (ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β j.val
    (toothLimit (ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse.oldTooth θ η U₀ n ⟨_,hc j t⟩)))

theorem twin_sync (α β:ℚ) (u:Oˣ)
    (hcom:∀j:S,∀{z:GI} {J:Ideal ZI} {ι:AA→+*PadicAlgCl j.val},
      Branch j.val z J ι→Chosen j.val z J (f j))
    (Q:Lens p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (hk:0<k) (e:ℕ) (hh:Tendsto (fun i=>height (r i)) U₀ atTop):
    ∀ᶠ i in U₀,∀j:S,∀[Fact j.val.Prime],
      inSync d (x j) e j.val α β (Q.unbeam u k (height (r i))) (roll θ (r i) (η i) u n)
        (φ ∘ twinSeries θ η d x f α β n U₀ hc j):=by
  apply eventually_all.mpr
  intro j
  have hz:∀t:Bool,∀ᶠ i in U₀,(2:Q.space k)^e∣ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β j.val
      (Q.unbeam u k (height (r i)) (roll θ (r i) (η i) u n
        (atVertex j.val (side d (x j) t) (f j))))-φ (twinSeries θ η d x f α β n U₀ hc j t):=
    fun t=>tooth_euler_three Q u φ hφ hk e hh θ η ⟨_,hc j t⟩ α β j.val
  filter_upwards [eventually_all.mpr hz] with i hi hj t
  exact ⟨f j,fun H=>hcom j H,hi t⟩

omit hinst in
theorem levy_paid (hp:Prime p) (P:S→Bool→PowerSeries (Store n))
    (Y:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t,(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t))∣Y t):
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    levy p P ≤ multiplicity p (Y false)+multiplicity p (Y true):=by
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  have h (t:Bool):=divisor_cost hp (hy t) (FiniteMultiplicity.of_prime_left hp (hy t))
    (fun j:S=>algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)) (hd t)
  refine ⟨fun j t=>(h t).1 j,?_⟩
  simp only [levy,exposure,Finset.sum_add_distrib]
  exact Nat.add_le_add (h false).2 (h true).2

theorem twins_paid (α β:ℚ) (u:Oˣ)
    (hcom:∀j:S,∀{z:GI} {J:Ideal ZI} {ι:AA→+*PadicAlgCl j.val},
      Branch j.val z J ι→Chosen j.val z J (f j))
    (Q:Lens p) (hp:Prime p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (hk:0<k) (hh:Tendsto (fun i=>height (r i)) U₀ atTop)
    (Y:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t,(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (twinSeries θ η d x f α β n U₀ hc j t))∣Y t):
    ∃P:S→Bool→PowerSeries (Store n),
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    levy p P ≤ multiplicity p (Y false)+multiplicity p (Y true) ∧
    ∀e:ℕ,∀ᶠ i in U₀,∀j:S,∀[Fact j.val.Prime],
      inSync d (x j) e j.val α β (Q.unbeam u k (height (r i))) (roll θ (r i) (η i) u n)
        (φ ∘ P j):=by
  have ht:=levy_paid hp _ Y hy hd
  exact ⟨_,ht.1,ht.2,fun e=>twin_sync θ η d x f hc α β u hcom Q φ hφ hk e hh⟩

end ReciprocalSums.CrossPrime.Triad.Braid
end

/-! Count both contributions at once: the cost of
discarding the odd places and the two undepleted physical factors.
All products and all lengths are at one and the same horizontal
prime. No comparison with the conjugate prime is made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.DescentCohomology.Braid (roll)
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves ReciprocalSums.Primary
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Limit Finset
open scoped Classical
local notation "O" => ℤ_[2]
variable {S:Finset ℕ} {n k:ℕ} {p:ArithmeticFiber n}

theorem debit_one {R:Type} [CommRing R] [IsDomain R] {p y z w:R}
    (hp:Prime p) (hy:y≠0) (hm:FiniteMultiplicity p y)
    (h:w*z∣y):
    w≠0 ∧ z≠0 ∧ multiplicity p w + multiplicity p z ≤ multiplicity p y:=by
  have hv:=mul_ne_zero_iff.mp (ne_zero_of_dvd_ne_zero hy h)
  have hd:=emultiplicity_le_emultiplicity_of_dvd_right (a:=p) h
  have hf:=FiniteMultiplicity.of_dvd h hm
  rw [hm.emultiplicity_eq_multiplicity,hf.emultiplicity_eq_multiplicity,
    multiplicity_mul hp hf] at hd
  exact ⟨hv.1,hv.2,by exact_mod_cast hd⟩

theorem debit_both (hp:Prime p) (P:S→Bool→PowerSeries (Store n))
    (Y Z:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t,(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t))*Z t∣Y t):
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    (∀t,Z t≠0) ∧
    levy p P+(multiplicity p (Z false)+multiplicity p (Z true))≤
      multiplicity p (Y false)+multiplicity p (Y true):=by
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  have h (t:Bool):=debit_one hp (hy t) (FiniteMultiplicity.of_prime_left hp (hy t)) (hd t)
  obtain ⟨hn,hc⟩:=levy_paid hp P _ (fun t=>(h t).1) (fun _=>dvd_refl _)
  refine ⟨hn,fun t=>(h t).2.1,?_⟩
  refine (Nat.add_le_add hc (le_refl _)).trans ?_
  rw [add_add_add_comm]
  exact Nat.add_le_add (h false).2.2 (h true).2.2

variable [∀j:S,Fact j.val.Prime]
    {χ:Quad ℚ} {r:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {η:∀j,cutGroup χ→*Digit (height (r j))}
    {f g:ℕ→cutGroup χ} {α β:ℚ}

theorem paid_places (hp:Prime p) (u:Oˣ) (Q:Lens p)
    (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (hk:0<k) (hh:Tendsto (fun i=>height (r i)) U₀ atTop)
    (hr:ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse.Labelled χ S f g)
    (Y Z:Bool→ArithmeticFiber n) (hy:∀t,Y t≠0)
    (hd:∀t:Bool,ReciprocalSums.CrossPrime.Triad.Pulse.tameLedger α β S θ η U₀ (two_mem two_adic_irreducible) n (if t then g else f)
      *Z t∣Y t):
    ∃(d:GI) (x:S→GI) (P:S→Bool→PowerSeries (Store n)),χ d≠1 ∧
    (∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0) ∧
    (∀t,Z t≠0) ∧
    levy p P+(multiplicity p (Z false)+multiplicity p (Z true))≤
      multiplicity p (Y false)+multiplicity p (Y true) ∧
    ∀e:ℕ,∀ᶠ i in U₀,∀j:S,∀[Fact j.val.Prime],
      inSync d (x j) e j.val α β (Q.unbeam u k (height (r i))) (roll θ (r i) (η i) u n)
        (φ ∘ P j):=by
  obtain ⟨d,x,v,hneg,hv,he⟩:=hr.square
  have ht (j:S) (t:Bool):atVertex j.val (side d (x j) t) (v j)∈cutGroup χ:=by
    rw [side,←he j t]
    exact Subtype.property _
  let P:=twinSeries θ η d x v α β n U₀ ht
  have hw (t:Bool):(∏j:S,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t))=
      ReciprocalSums.CrossPrime.Triad.Pulse.tameLedger α β S θ η U₀ (two_mem two_adic_irreducible) n (if t then g else f):=by
    apply Finset.prod_congr rfl
    intro j _
    have ha:(⟨_,ht j t⟩:cutGroup χ)=(if t then g else f) j.val:=by
      apply Subtype.ext
      exact (he j t).symm.trans (by cases t <;> rfl)
    change live (two_mem two_adic_irreducible) n (ReciprocalSums.CrossPrime.Triad.Pulse.localEuler α β j.val
      (toothLimit (ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse.oldTooth θ η U₀ n ⟨_,ht j t⟩)))=_
    rw [ha]
  obtain ⟨hn,hz,hc⟩:=debit_both hp P Y Z hy (fun t=>by rw [hw];exact hd t)
  refine ⟨d,x,P,hneg,hn,hz,hc,?_⟩
  intro e
  exact twin_sync θ η d x v ht α β u (fun j {_ _ _} h => hv j h) Q φ hφ hk e hh

end ReciprocalSums.CrossPrime.Triad.Braid
end
