import ReciprocalSums.Cohomology.CrossMBraidPlace
import ReciprocalSums.LocalOperators.Quays

/-! Coboundary prices and paired points for the actual split cubic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω ι Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.Frobenius Filter Finset
open ReciprocalSums.EllipticCurves (Site)
open ReciprocalSums.EllipticCurves.Tower (twistedRes)
open ReciprocalSums.DescentCohomology.Braid (Motion)
open scoped Classical Topology

section
variable {K:Type} [Field K] [CharZero K] {α β:K} {I:Type} [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {e:ℕ} {X Y:Γ K→I→Geom α β} {x y:I→Geom α β}
namespace Braid
def dot (b:Γ K→I) (g:Γ K) (x:I→Geom α β) (j:I):Geom α β:=G5.CTSk.act (stable α β) g (x (j+b g))

def light (e:ℕ) (x:I→Geom α β):Prop:=∀j,(2:ℕ)^e • x j=0

def slip (b:Γ K→I) (x:I→Geom α β) (g:Γ K):=dot b g x-x
def paid (H:Subgroup (Γ K)) (b:Γ K→I) (e:ℕ)
    (X:Γ K→I→Geom α β) (R:Set (Γ K)):Prop:=
  ∃x:I→Geom α β,light e x ∧ ∀g∈H,g∈R→X g=slip b x g


private theorem keep {A:Type} [AddCommGroup A] (k l:ℕ) {v:A} (h:k • v=0) :
    k • (l • v)=0 := by rw [smul_comm,h,smul_zero]

lemma nat_sub {A:Type} [AddCommGroup A] (k:ℕ) (x y:A) : k • (x-y)=k • x-k • y:=smul_sub k x y
lemma nat_comm {A:Type} [AddCommGroup A] (k l:ℕ) (x:A) : k • (l • x)=l • (k • x):=smul_comm k l x
lemma nat_zero {A:Type} [AddCommGroup A] (k:ℕ) : k • (0:A)=0:=by simp
lemma nat_sum {A T:Type} [AddCommGroup A] (k:ℕ) (S:Finset T) (f:T→A) :
    k • (∑i∈S,f i) = ∑i∈S,k • f i := by rw [Finset.smul_sum]

lemma light.times (hx:light e x) (c:ℕ):light e (c • x):=
  fun j=>keep _ _ (hx j)

lemma dot_times (b:Γ K→I) (g:Γ K) (c:ℕ) (x:I→Geom α β):
    dot b g (c • x)=c • dot b g x:=by
  funext j
  exact map_nsmul (G5.CTSk.actHom (stable α β) g) c (x (j+b g))


lemma paid.times {R:Set (Γ K)} (h:paid H b e X R) (c:ℕ):
    paid H b e (c • X) R:=by
  obtain ⟨x,hx,hh⟩:=h
  refine ⟨c • x,hx.times c,fun g hg hR=>?_⟩
  rw [Pi.smul_apply,hh g hg hR,slip,slip,dot_times,nat_sub]

lemma paid.of_zero {R:Set (Γ K)} (h:∀g∈H,g∈R→X g=0):paid H b e X R:=by
  refine ⟨0,fun j=>smul_zero _,fun g hg hR=>?_⟩
  rw [h g hg hR]
  funext j
  change 0=G5.CTSk.actHom (stable α β) g 0-0
  rw [map_zero,sub_zero]
end Braid

lemma Thread.times (hx:Thread H b e X) (c:ℕ):Thread H b e (c • X):=by
  refine ⟨fun g hg j=>Braid.keep _ _ (hx.apt g hg j),fun j g=>?_,fun g hg f hf j=>?_⟩
  · exact (hx.near j g).mono fun f he=>congrArg (c • ·) he
  simp only [Pi.smul_apply,hx.law g hg f hf,nsmul_add]
  exact congrArg (· + c • X g j) (map_nsmul (G5.CTSk.actHom (stable α β) g) c (X f (j+b g))).symm
end

namespace Braid
variable {χ:Quad ℚ} {α β:ℚ} {I:Type} [AddCommGroup I] {e:ℕ}
    {a₀ b₀:Γ ℚ} {b:Γ ℚ→I}

lemma restrict_times (v:Site) (z:GI) (l:ℕ) (X:Γ ℚ→I→Geom α β):
    restrictAt v z (l • X)=l • restrictAt v z X:=by
  funext g j
  exact map_nsmul (Triad.place α β v z) l (X (twistedRes v z g) j)
def shiftedPair (α β:ℚ) (b:Γ ℚ→I) (Y:I→Geom α β) (g:Γ ℚ) (j:I):Geom α β:=
  G5.CTSk.act (stable α β) g (Y (j+b g))-Y j

theorem pair_thread (hb:Motion (cutGroup χ) b) (Y:I→Geom α β)
    (hy:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g ((2:ℕ)^e • Y (j+b g))=(2:ℕ)^e • Y j):
    Thread (cutGroup χ) b e (shiftedPair α β b Y):=by
  refine ⟨fun g hg j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · change (2:ℕ)^e • (G5.CTSk.actHom (stable α β) g (Y (j+b g))-Y j)=0
    rw [nat_sub,←map_nsmul,sub_eq_zero]
    exact hy g hg j
  · filter_upwards [hb.near g,loc_move (Y (j+b g)) g] with h hh hi
    rw [shiftedPair,hh,hi,shiftedPair]
  rw [shiftedPair,shiftedPair,shiftedPair,hb.plus g hg f hf,←add_assoc,G5.CTSk.act_mul]
  change _=G5.CTSk.actHom (stable α β) g (_-_)+_
  rw [map_sub]
  change _=(G5.CTSk.act (stable α β) g _ - G5.CTSk.act (stable α β) g _)+_
  abel

def orient (α β:ℚ) (a₀ b₀:Γ ℚ) (D:I→Geom α β) (j:I):Geom α β:=
  G5.CTSk.act (stable α β) (a₀⁻¹*b₀) (D (-j))

theorem oriented_thread (hb:Motion (cutGroup χ) b) (hs:χ b₀=χ a₀)
    {P D:I→Geom α β} (hd:∀j,(2:ℕ)^e • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g)):
    Thread (cutGroup χ) b e (shiftedPair α β b (orient α β a₀ b₀ D)):=by
  have hz:a₀⁻¹*b₀∈cutGroup χ:=by
    change χ (a₀⁻¹*b₀)=1
    rw [map_mul,map_inv,hs,inv_mul_cancel]
  refine pair_thread hb _ fun g hg j=>?_
  change G5.CTSk.act (stable α β) g ((2:ℕ)^e • G5.CTSk.actHom (stable α β) (a₀⁻¹*b₀) (D (-(j+b g))))=
    (2:ℕ)^e • G5.CTSk.actHom (stable α β) (a₀⁻¹*b₀) (D (-j))
  rw [←map_nsmul,←map_nsmul,hd,hd]
  change G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) (a₀⁻¹*b₀) _) = G5.CTSk.act (stable α β) (a₀⁻¹*b₀) _
  rw [hp _ hz,hp _ hz,hp _ hg]
  congr 1
  abel


end Braid
end ReciprocalSums.CrossPrime.Triad
end
