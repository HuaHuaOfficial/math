import ReciprocalSums.GaloisActions.CrossGTrim
import ReciprocalSums.GaloisActions.CrossGCross

/-! A strict difference can be known at a much higher torsion precision than
its actual value.  The lowering premium is fixed at each original odd place;
it uses neither e = E - b nor a choice of compatible high primitives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.WeilPairing.FixedOdd
open Finset MulAction
open scoped Classical Topology Pointwise
local notation "O" => ℤ_[2]
section
variable {χ:Quad ℚ} {α β:ℚ} {e E k B C:ℕ} {q:ℕ} [Fact q.Prime]
    {H:Subgroup GI} {I V R J:Type} [AddCommGroup I] [CommRing V]
    [CommRing R] [Algebra O V] [Fintype J] {a:I→V} {a':I→R} {b:GI→I}
    {X:GI→V→+Geom α β} {X₀ X₁:GI→R→+Geom α β}

theorem at_source (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    (hv:∀g,atVertex q d g∈H)
    (h0:∀g,InQ P (atVertex q d g)→b (atVertex q d g)=0)
    (ha:a' 0=1) (c:R)
    (hc:Braid.cleared H b E (fun g j=>X₀ g (c*a' j)) 0 q d):
    ∃u:Geom (α:ℚ_[q]) (β:ℚ_[q]),(2:ℕ)^E • u=0 ∧
      ∀g,InQ P (atVertex q d g)→
      Triad.place α β (vertex q) d (X₀ (atVertex q d g) c)=G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g u-u:=by
  have hp:Braid.paid (ReciprocalSums.DescentCohomology.Braid.subPlace H q d) (b ∘ atVertex q d) E
      (Triad.restrictAt (vertex q) d (fun g j=>X₀ g (c*a' j))) {g|InQ P (atVertex q d g)}:=by
    rcases hc with ⟨u,hu,he⟩|⟨P',hP',hq',hs,⟨u,hu,he⟩,_⟩
    · exact ⟨u,hu,fun g hg _=>he g hg trivial⟩
    exact ⟨u,hu,fun g hg hL=>he g hg (ReciprocalSums.DescentCohomology.Weave.InQ_transfer (p:=q) (hs g) hL)⟩
  obtain ⟨u,hu,he⟩:=hp
  refine ⟨u 0,hu 0,fun g hg=>?_⟩
  have h':=(congrFun (he g (hv g) hg) 0).trans
    (slip_zero (b:=b ∘ atVertex q d) u g (h0 g hg))
  have h'' : Triad.place α β (vertex q) d (X₀ (atVertex q d g) (c*a' 0)) =
      Triad.place α β (vertex q) d (X₀ (atVertex q d g) c) := by rw [ha,mul_one]
  exact h''.symm.trans h'

def trim_fee (ho:q≠2) (hα:α≠0) (hm:β≠0) (hl:α≠β) :=
  inertia_trim (α:=(α:ℚ_[q])) (β:=(β:ℚ_[q])) ho (place_ne_zero (vertex q) hα) (place_ne_zero (vertex q) hm) ((placeMap (vertex q)).injective.ne hl)

private theorem trim_payment (ho:q≠2) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (hC:(trim_fee ho hα hm hl).choose ≤ C)
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    {i:AA→+*(PadicAlgCl q)} (hd:Branch q d P i)
    (φ:Geom α β→+Geom (α:ℚ_[q]) (β:ℚ_[q])) (D:Γ ℚ_[q]→Geom α β)
    (u:Geom (α:ℚ_[q]) (β:ℚ_[q])) (hu:(2:ℕ)^E • u=0)
    (hδ:∀g:Γ ℚ_[q],InQ P (atVertex q d g)→φ (D g)=G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g u-u)
    (hD:∀g,(2:ℕ)^e • D g=0) :
    ∃t:Geom (α:ℚ_[q]) (β:ℚ_[q]),(2:ℕ)^e • t=0 ∧ ∀g:Γ ℚ_[q],InQ P (atVertex q d g)→
      φ ((2:ℕ)^C • D g)=G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g t-t:=by
  have hlow (g:Γ ℚ_[q]) (hg:InQ P (atVertex q d g)):
      (2:ℕ)^e • (G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g u-u)=0:=by
    rw [←hδ g hg,←map_nsmul,hD g,map_zero]
  obtain ⟨z,hz,hz'⟩:=(trim_fee ho hα hm hl).choose_spec d P i hd u hu hlow
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hC
  refine ⟨(2:ℕ)^j • z,by rw [Braid.nat_comm,hz,Braid.nat_zero],?_⟩
  intro g hg
  change _=G5.CTSk.actHom (stable (α:ℚ_[q]) (β:ℚ_[q])) g ((2:ℕ)^j • z)-(2:ℕ)^j • z
  rw [map_nsmul φ,hδ g hg,map_nsmul,←Braid.nat_sub]
  change _=(2:ℕ)^j • (G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g z-z)
  rw [hz' g hg,hj,add_comm _ j,pow_add,mul_smul]

theorem charge_difference (M:Dial J V) (ho:q≠2) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (hC:(trim_fee ho hα hm hl).choose ≤ C)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a) (ha':a' 0=1) (hx:Thread H a b e X)
    (hxc:Thread H a b e ((2:ℕ)^C • X)) (T:V→+*R)
    (he:∀g∈H,∀v,X g v=(2:ℕ)^B • (X₁ g (T v)-X₀ g (T v)))
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    {i:AA→+*(PadicAlgCl q)} (hd:Branch q d P i)
    (hv:∀g,atVertex q d g∈H)
    (h0:∀g,InQ P (atVertex q d g)→b (atVertex q d g)=0)
    (hc:∀c:R,Braid.cleared H b E (fun g j=>X₀ g (c*a' j)) 0 q d)
    (hf:∀c:R,Braid.cleared H b E (fun g j=>X₁ g (c*a' j)) 0 q d):
    paid (ReciprocalSums.DescentCohomology.Braid.subPlace H q d) a (b ∘ atVertex q d) e
      (restrictAt (vertex q) d ((2:ℕ)^C • X)) {g|InQ P (atVertex q d g)}:=by
  refine basis_paid M ha (hxc.at_place (vertex q) d) (L:={g|InQ P (atVertex q d g)})
    (fun g _ hg=>h0 g hg) ?_
  intro v
  obtain ⟨u₀,hu₀,he₀⟩:=at_source (X₀:=X₀) d P hv h0 ha' (T v) (hc _)
  obtain ⟨u₁,hu₁,he₁⟩:=at_source (X₀:=X₁) d P hv h0 ha' (T v) (hf _)
  let u:Geom (α:ℚ_[q]) (β:ℚ_[q]):=(2:ℕ)^B • (u₁-u₀)
  have hu:(2:ℕ)^E • u=0:=by
    unfold u
    rw [Braid.nat_comm,Braid.nat_sub,hu₁,hu₀,sub_self,Braid.nat_zero]
  have hδ (g:Γ ℚ_[q]) (hg:InQ P (atVertex q d g)):
      Triad.place α β (vertex q) d (X (atVertex q d g) v)=G5.CTSk.act (stable (α:ℚ_[q]) (β:ℚ_[q])) g u-u:=by
    rw [he _ (hv g),map_nsmul,map_sub,he₁ g hg,he₀ g hg]
    change _ = G5.CTSk.actHom (stable (α:ℚ_[q]) (β:ℚ_[q])) g ((2:ℕ)^B • (u₁-u₀)) - (2:ℕ)^B • (u₁-u₀)
    rw [map_nsmul,map_sub,←Braid.nat_sub]
    congr 1
    change (G5.CTSk.actHom (stable (α:ℚ_[q]) (β:ℚ_[q])) g u₁-u₁)-(G5.CTSk.actHom (stable (α:ℚ_[q]) (β:ℚ_[q])) g u₀-u₀)=_
    abel
  obtain ⟨z,hz,hz'⟩:=trim_payment ho hα hm hl hC d P hd (Triad.place α β (vertex q) d)
    (fun g=>X (atVertex q d g) v) u hu hδ (fun g=>hx.apt _ (hv g) v)
  refine ⟨z,hz,fun g _ hg=>?_⟩
  have hh : ((2:ℕ)^C • X) (atVertex q d g) v=(2:ℕ)^C • X (atVertex q d g) v:=by
    rw [Pi.smul_apply,AddMonoidHom.nsmul_apply]
  exact (congrArg (Triad.place α β (vertex q) d) hh).trans (hz' _ hg)

def discount (α β:ℚ) (hα:α≠0) (hm:β≠0) (hl:α≠β) {S:Finset ℕ} (hS:∀q∈S,q.Prime ∧ ¬q∣2):ℕ:=
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  ∑j:S,(trim_fee (ne_of_gt (Braid.old_gt hS j)) hα hm hl).choose

theorem discount_pass (hα:α≠0) (hm:β≠0) (hl:α≠β) {S:Finset ℕ} (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hq:q∈S) (ho:q≠2) :
    (trim_fee ho hα hm hl).choose ≤ discount α β hα hm hl hS:=by
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  exact Finset.single_le_sum (f:=fun j:S=>(trim_fee (ne_of_gt (Braid.old_gt hS j)) hα hm hl).choose)
    (fun _ _=>Nat.zero_le _) (mem_univ (⟨q,hq⟩:S))

end
section Transfer
variable {χ:Quad ℚ} {α β:ℚ} {e E B C n:ℕ} {q:ℕ} [Fact q.Prime]
    {H:Subgroup GI} {I V R J:Type} [AddCommGroup I] [CommRing V]
    [CommRing R] [Algebra O V] [Fintype J] {a:I→V} {a':I→R} {b:GI→I}
    {X:GI→R→+Geom α β} {Y:GI→V→+Geom α β}

def reduceRow {K:Type} [Field K] [CharZero K] {α β:K}
    (T:V→+*R) (X:Γ K→R→+Geom α β) (g:Γ K):V→+Geom α β :=
  (X g).comp T.toAddMonoidHom

theorem reduce_at (T:V→+*R) (X:GI→R→+Geom α β) (g:GI) (x:V):
    reduceRow T X g x=X g (T x) := rfl

theorem Thread.reduce [Algebra O R] (T:V→+*R) (ht:∀j,T (a j)=a' j)
    (hx:Thread H a' b e X) : Thread H a b e (reduceRow T X) := by
  refine ⟨fun g hg x=>hx.apt g hg (T x),fun x=>hx.near (T x),?_⟩
  intro g hg f hf
  apply AddMonoidHom.ext
  intro v
  rw [reduce_at,hx.law _ hg _ hf,AddMonoidHom.add_apply,AddMonoidHom.add_apply,
    step_at,step_at,reduce_at,reduce_at,map_mul T,ht]

theorem Thread.rescale (B:ℕ)
    (hx:Thread H a b e Y) : Thread H a b e (B • Y) := by
  refine ⟨fun g hg x=>?_,fun x g=>?_,?_⟩
  · rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,Braid.nat_comm,hx.apt _ hg,Braid.nat_zero]
  · filter_upwards [hx.near x g] with f hf
    rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,Pi.smul_apply,AddMonoidHom.nsmul_apply]
    exact congrArg (fun w=>B • w) hf
  intro g hg f hf
  apply AddMonoidHom.ext
  intro v
  simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,hx.law _ hg _ hf,AddMonoidHom.add_apply,
    step_at,smul_add]
  exact congrArg (fun x=>B • Y g v+x) (map_nsmul (G5.CTSk.actHom (stable α β) g) B _).symm

private lemma paid_reduce_all [Algebra O R] (T:V→+*R) (ht:∀j,T (a j)=a' j)
    {K:Type} [Field K] [CharZero K] {μ ν:K} {H:Subgroup (Γ K)} {b:Γ K→I}
    {L:Set (Γ K)} {X:Γ K→R→+Geom μ ν}
    (hx:paid H a' b e X L) :
    paid H a b e (reduceRow T X) L := by
  obtain ⟨x,hc,he⟩:=hx
  refine ⟨x.comp T.toAddMonoidHom,fun v=>hc (T v),?_⟩
  intro g hg hL
  apply AddMonoidHom.ext
  intro v
  change X g (T v)=_
  rw [he g hg hL]
  change G5.CTSk.act (stable μ ν) g (x (a' (b g)*T v))-x (T v)=G5.CTSk.act (stable μ ν) g (x (T (a (b g)*v)))-x (T v)
  rw [map_mul T,ht]

theorem paid_reduce [Algebra O R] (T:V→+*R) (ht:∀j,T (a j)=a' j)
    {d:GI} {L:Set (Γ ℚ_[q])}
    (hx:paid (ReciprocalSums.DescentCohomology.Braid.subPlace H q d) a' (b ∘ atVertex q d) e (restrictAt (vertex q) d X) L):
    paid (ReciprocalSums.DescentCohomology.Braid.subPlace H q d) a (b ∘ atVertex q d) e
      (restrictAt (vertex q) d (reduceRow T X)) L := by
  exact paid_reduce_all T ht hx

open Radial (Tape Strict)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.LocalTwo
open scoped ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
variable {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:Polynomial (Store n)} (T:V→+*AdjoinRoot p)
    {α₀:I→AdjoinRoot p} {F₂:cutField χ→+*k₂} {s v:Γ (cutField χ)→ℕ}
    {Z Z₀ Z₁:Tape (α:cutField χ) (β:cutField χ) p} {S:Finset ℕ} {r:ℕ}

theorem old_strict (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hC:discount α β hα hm hl hS ≤ C) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a) (ht:∀j,T (a j)=α₀ j)
    (hph:∀g∈cutGroup χ,α₀ (b g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hxZ:Z=(2:ℕ)^B • (Z₁-Z₀))
    (hq:q∈S) (ho:q≠2)
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) q]
    {j:AA→+*(PadicAlgCl q)} (hd:Branch q d P j)
    (hv:∀g,atVertex q d g∈cutGroup χ)
    (h0:∀g,InQ P (atVertex q d g)→b (atVertex q d g)=0)
    (hc:∀c,Braid.cleared (cutGroup χ) b E (Braid.strand A i α β α₀ Z₀ c) 0 q d)
    (hf:∀c,Braid.cleared (cutGroup χ) b E (Braid.strand A i α β α₀ Z₁ c) 0 q d):
    paid (ReciprocalSums.DescentCohomology.Braid.subPlace (cutGroup χ) q d) a (b ∘ atVertex q d) e
      (restrictAt (vertex q) d ((2:ℕ)^C • reduceRow T (weft A i α β Z)))
      {g|InQ P (atVertex q d g)}:=by
  have ha₀:α₀ 0=1:=by rw [←ht,ha.origin,map_one]
  have hw:=Thread.reduce T ht (weft_thread A he hx hph)
  refine charge_difference (X₀:=weft A i α β Z₀) (X₁:=weft A i α β Z₁)
    (B:=B) (E:=E) M ho hα hm hl ((discount_pass hα hm hl hS hq ho).trans hC)
    ha ha₀ hw (hw.rescale _) T ?_ d P hd hv h0 hc hf
  intro g _ x
  rw [reduce_at,weft_at,hxZ,Pi.smul_apply,AddMonoidHom.nsmul_apply,Pi.sub_apply,
    AddMonoidHom.sub_apply,map_nsmul,map_sub,weft_at,weft_at]

end Transfer

end ReciprocalSums.CrossPrime.Triad.Weave
end
