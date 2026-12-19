import ReciprocalSums.Descent.QuadraticPairs.Source
import ReciprocalSums.Descent.QuadraticPairs.Bare

/-! A relation in the *geometric* Kummer cochains imposes a
divisibility on the original analytic readout, not just on
a rank-one scalar test. There is no loss depending on h or e. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {V:Type} [CommRing V] [Algebra O V]
  {I J:Type} [AddCommGroup I] [Fintype J] [Fintype I]
  {a:I→V} {s t:G→I}
  {m ε:ℚ} {K e n h:ℕ} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G}
  {Z:Points (m:C)→+C} {f:G} {x:L} {d:I}

def signal (a:I→V) (b:ZMod (2^n)→I→O) : V:=
  ∑i,principal b i • a i

namespace Dial
variable (M:Dial J V)

lemma divide_coeff {z:V} (H:∀v:V,(2:O)^e∣M.coeff (v*z)):(2:V)^e∣z:=by
  rw [←M.b.sum_repr z]
  refine Finset.dvd_sum fun j _=>?_
  have h:=H (M.c j)
  rw [mul_comm,M.coefficient] at h
  obtain ⟨t,ht⟩:=h
  rw [ht,mul_smul,Algebra.smul_def,map_pow,map_ofNat]
  exact dvd_mul_right _ _

def price (e:ℕ) (a:I→V) (c v:V) (i:I):ℕ:=
  (PadicInt.toZModPow e (M.coeff (v*(c*a i)))).val

lemma trace_signal (v c:V) (b:ZMod (2^n)→I→O) (j:ℕ) :
    M.coeff (v*((2:V)^j*c*signal a b))=
      (2:O)^j*(∑i,M.coeff (v*(c*a i))*principal b i):=by
  simp only [signal,mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [mul_smul_comm,mul_smul_comm,map_smul,smul_eq_mul]
  rw [show v*((2:V)^j*c*a i)=(2:O)^j • (v*(c*a i)) by
    rw [Algebra.smul_def,map_pow,map_ofNat];ring,map_smul,smul_eq_mul]
  ring

lemma divide_weight (c:V) (b:ZMod (2^n)→I→O) (j:ℕ)
    (w:∀v:V,(2:O)^e ∣ (2:O)^j * (∑i,(M.price e a c v i:O)*principal b i)) :
    (2:V)^e ∣ (2:V)^j*c*signal a b:=by
  apply M.divide_coeff
  intro v
  rw [M.trace_signal]
  have h:=w v
  have zero (x:O) : (2:O)^e∣x ↔ (PadicInt.toZModPow e) x=0:=by
    rw [←Ideal.mem_span_singleton,←RingHom.mem_ker,PadicInt.ker_toZModPow]
    simp
  simp only [zero,map_mul,map_sum,price,map_natCast,ZMod.natCast_zmod_val] at h ⊢
  exact h

variable (hm:(m:k)≠0) (hl:(m:k)≠1)

theorem source_signal (ha:Wave e a) (hs:Hand s)
    (c:V) (D:Board (m:k) s e) (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) {b:ZMod (2^n)→I→O}
    (hc:CloudLog m g ζ Z f x h d (fun i=>(2:ℕ)^e • D.val i) b)
    (sample:Sample K ε m) (hZ:NormalLog (m:=m) Z)
    (r:I) (hr:a r= -1) (hd:∀i,D.val (i-r)= -D.val i)
    (hf:∀σ∈inertia,σ ζ=ζ→s σ=0)
    (ht:∀σ∈inertia,σ ζ= -ζ→s σ=r)
    (he:Exact (rotor hm hl ha hs) (M.source a c D)) :
    (2:V)^e ∣ (2:V)^(2*(n+2))*c*signal a b:=by
  obtain ⟨P,hP⟩:=he
  apply M.divide_weight
  intro v
  have hu (σ:G) : (∑i,M.price e a c v i • shifted (m:k) s D.val σ i)=
      act (m:k) σ (P (a (s σ)*v)).val-(P v).val:=by
    rw [show (∑i,M.price e a c v i • shifted (m:k) s D.val σ i)=
      (M.source a c D σ v).val from (M.source_value ..).symm,hP]
    rfl
  refine hc.bound mark hζ hx sample hZ (M.price e a c v) hd (fun _=>rfl)
    (show (2:ℕ)^e • (P v).val=0 from (P v).property) ?_ ?_
  · intro σ hσ hz
    simpa only [shifted,hf σ hσ hz,sub_zero,ha.origin,one_mul] using hu σ
  intro σ hσ hz
  have hh:=hu σ
  simp only [shifted,ht σ hσ hz,hr,neg_one_mul,map_neg] at hh
  exact hh

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
