import ReciprocalSums.WeilPairing.Full

/-! Local Frobenius and inertia are independent of the chosen global
label. This is simultaneous for all embeddings at a fixed rational
prime, not a separate existential choice of local Frobenius per label. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
local notation "G" => Γ ℚ_[p]
variable {b a:GI} {Q R:Ideal ZI} {i j:AA→+*PadicAlgCl p}

theorem Branch.reflect (H:Branch p b Q i) {g:G} {d:ℕ}
    (hg:∀x:PadicAlgCl p,‖x‖≤1→‖g x-x^d‖<1) :
    ∀x:ZI,Ideal.Quotient.mk Q (atVertex p b g • x)=Ideal.Quotient.mk Q x ^d:=by
  intro x
  suffices he:atVertex p b g • x-x^d∈Q by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow] at he
    exact sub_eq_zero.mp he
  apply (H.near _).mpr
  rw [map_sub,map_pow,map_sub,map_pow]
  change ‖i (atVertex p b g (algebraMap ZI AA x))-i (algebraMap ZI AA x)^d‖<1
  rw [H.lift]
  exact hg _ (H.max x)

theorem Branch.transfer [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    (H:Branch p b Q i) (H':Branch p a R j) {g:G} {d:ℕ}
    (hg:∀x:ZI,Ideal.Quotient.mk Q (atVertex p b g • x)=Ideal.Quotient.mk Q x ^d) :
    ∀x:ZI,Ideal.Quotient.mk R (atVertex p a g • x)=Ideal.Quotient.mk R x ^d:=by
  exact H'.reflect (fun _ hx=>H.read hg hx)

theorem Branch.transfer_inertia [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    (H:Branch p b Q i) (H':Branch p a R j) {g:G}
    (hg:InQ Q (atVertex p b g)) : InQ R (atVertex p a g):=by
  intro x
  simpa only [pow_one] using H.transfer H' (d:=1) (g:=g) (fun z=>by rw [hg z,pow_one]) x

theorem common_frob (p:ℕ) [Fact p.Prime] :
    ∃f:Γ ℚ_[p],∀{b:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl p},Branch p b Q i→
    ∀x:ZI,Ideal.Quotient.mk Q (atVertex p b f • x)=Ideal.Quotient.mk Q x ^p:=by
  obtain ⟨Q,hQ,hc,i,H⟩:=branch (r:=p) 1
  letI:=hQ
  letI:=hc
  obtain ⟨f,hf⟩:=H.source
  exact ⟨f,fun {_ _ _} H'=>H.transfer H' hf⟩

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! The fixed ordinary place and its opposite use exactly the same
local Frobenius. The orientation change acts on both characters. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
local notation "G" => Γ ℚ_[p]
variable {b a:GI} {Q R:Ideal ZI} {i j:AA→+*PadicAlgCl p}
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
  {d h r:ℕ} {ψ:H→*ReciprocalSums.OnePlace.Digit h} {u:H}

theorem opposite_vertex (g:G) :
    atVertex p a g=(a*b⁻¹)*atVertex p b g*(a*b⁻¹)⁻¹:=by
  change a*resGal (placeMap (vertex p)) g*a⁻¹=
    (a*b⁻¹)*(b*resGal (placeMap (vertex p)) g*b⁻¹)*(a*b⁻¹)⁻¹
  group

theorem opposite_char (hθ:Visible H S θ) (hψ:ReciprocalSums.RayClassGroups.Signed r u ψ)
    (hn:a*b⁻¹∉H) {g:G} (hb:atVertex p b g∈H) (ha:atVertex p a g∈H) :
    θ ⟨atVertex p a g,ha⟩=(θ ⟨atVertex p b g,hb⟩)⁻¹ ∧
    ψ ⟨atVertex p a g,ha⟩=(ψ ⟨atVertex p b g,hb⟩)⁻¹:=
  ⟨hθ.2.2.1 _ hn _ _ (opposite_vertex (a:=a) (b:=b) g),hψ.2.2.2 _ hn _ _ (opposite_vertex (a:=a) (b:=b) g)⟩

theorem old_prime (hθ:Visible H S θ) (hs:p∈S) (f:G)
    (hf:∀{x:GI} {P:Ideal ZI} {j:AA→+*PadicAlgCl p},Branch p x P j→
       ∀t:ZI,Ideal.Quotient.mk P (atVertex p x f • t)=Ideal.Quotient.mk P t ^p) (b:GI) :
    AbsoluteFrob p (atVertex p b f) ∧ atVertex p b f∈H:=by
  obtain ⟨Q,hQ,hc,i,H'⟩:=branch (r:=p) b
  have hh:AbsoluteFrob p (atVertex p b f):=⟨Q,hQ,hc,hf H'⟩
  exact ⟨hh,(hθ.2.2.2.2.2 p hs).1 _ hh⟩

def twinAddress (θ:H→*ReciprocalSums.OnePlace.Dyadic)
    (ψ:H→*ReciprocalSums.OnePlace.Digit h) (c:ZMod (2^(d+1))) (v:H) :
    ZMod (2^(d+1)) × ZMod (2^h) := (c*(shave (d+1) (θ v)).toAdd,(ψ v).toAdd)

theorem opposite_address (hθ:Visible H S θ) (hψ:ReciprocalSums.RayClassGroups.Signed r u ψ)
    (hn:a*b⁻¹∉H) {g:G} (hb:atVertex p b g∈H) (ha:atVertex p a g∈H)
    (c:ZMod (2^(d+1))) :
    twinAddress θ ψ c ⟨atVertex p a g,ha⟩= -twinAddress θ ψ c ⟨atVertex p b g,hb⟩:=by
  obtain ⟨ht,hv⟩:=opposite_char hθ hψ hn hb ha
  unfold twinAddress
  rw [ht,hv,map_inv]
  apply Prod.ext
  · exact mul_neg _ _
  rfl

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! Canonical values on both branches at once, including the sign and
finite coefficient projection. The arithmetic Frobenius is chosen
before all labels and their residue data. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
local notation "G" => Γ ℚ_[p]
variable {b a:GI} {Q R:Ideal ZI} {i j:AA→+*PadicAlgCl p}
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
  {d h r:ℕ} {ψ:H→*ReciprocalSums.OnePlace.Digit h} {u:H}

theorem inside_char {C:Type} [CommGroup C] (P:H→*C)
    (hn:a*b⁻¹∈H) {g:G} (hb:atVertex p b g∈H) (ha:atVertex p a g∈H) :
    P ⟨atVertex p a g,ha⟩=P ⟨atVertex p b g,hb⟩:=by
  let t:H:=⟨a*b⁻¹,hn⟩
  have ht:(⟨atVertex p a g,ha⟩:H)=t*⟨atVertex p b g,hb⟩*t⁻¹:=
    Subtype.ext (opposite_vertex (a:=a) (b:=b) g)
  rw [ht,map_mul,map_mul,map_inv,mul_comm (P t),mul_assoc,mul_inv_cancel,mul_one]

theorem inside_address (θ:H→*ReciprocalSums.OnePlace.Dyadic)
    (ψ:H→*ReciprocalSums.OnePlace.Digit h) (hn:a*b⁻¹∈H)
    {g:G} (hb:atVertex p b g∈H) (ha:atVertex p a g∈H) (c:ZMod (2^(d+1))) :
    twinAddress θ ψ c ⟨atVertex p a g,ha⟩=twinAddress θ ψ c ⟨atVertex p b g,hb⟩:=by
  unfold twinAddress
  rw [inside_char θ hn hb ha,inside_char ψ hn hb ha]

theorem paired_frob (hθ:Visible H S θ) (hψ:ReciprocalSums.RayClassGroups.Signed r u ψ)
    (hs:p∈S) (c:ZMod (2^(d+1))) :
    ∃f:G,
    (∀{x:GI} {P:Ideal ZI} {j:AA→+*PadicAlgCl p},Branch p x P j→
       ∀t:ZI,Ideal.Quotient.mk P (atVertex p x f • t)=Ideal.Quotient.mk P t ^p) ∧
    ∃y:ZMod (2^(d+1)) × ZMod (2^h),∀a:GI,AbsoluteFrob p (atVertex p a f) ∧
    ∃ha:atVertex p a f∈H,twinAddress θ ψ c ⟨atVertex p a f,ha⟩=
      if a∈H then y else -y:=by
  obtain ⟨f,hf⟩:=common_frob p
  obtain ⟨_,hb⟩:=old_prime hθ hs f hf 1
  refine ⟨f,@hf,twinAddress θ ψ c ⟨atVertex p 1 f,hb⟩,?_⟩
  intro a
  obtain ⟨hfr,ha⟩:=old_prime hθ hs f hf a
  refine ⟨hfr,ha,?_⟩
  split
  next h =>exact inside_address (a:=a) (b:=1) (g:=f) θ ψ (by simpa using h) hb ha c
  next h =>exact opposite_address (a:=a) (b:=1) (g:=f) hθ hψ (by simpa using h) hb ha c

end ReciprocalSums.WeilPairing.FixedOdd
end
