import AstraCTLocal

/-!
# The finite p-Selmer group in Corollary 1.3(ii)

The coefficient group is E[p]. A cocycle taking values there is exactly
a continuous E-valued cocycle killed by p. The coboundaries are taken only
from E[p]. Localization is tested in H¹(k_v,E), including the real place.
-/
noncomputable section
namespace G5.CTSk
open WeierstrassCurve
open scoped Classical
variable {W : Affine ℚ} (P : Presentation W) (p : ℕ)

abbrev torsionZ := killed (ZOne (global_stable P)) p
abbrev torsionB :=
  ((killed (Geometric P) p).map (boundary (global_stable P))).addSubgroupOf (torsionZ P p)
abbrev torsionH := ↥(torsionZ P p) ⧸ torsionB P p

def torsionClass : torsionZ P p →+ torsionH P p := QuotientAddGroup.mk' _

theorem class_zero (f : torsionZ P p) :
    torsionClass P p f = 0 ↔ ∃ Q : Geometric P, p • Q = 0 ∧
      boundary (global_stable P) Q = f.val :=
  (QuotientAddGroup.eq_zero_iff f).trans AddSubgroup.mem_map

theorem class_surjective : Function.Surjective (torsionClass P p) :=
  QuotientAddGroup.mk'_surjective _

def forgetP : torsionH P p →+ HOne (global_stable P) :=
  QuotientAddGroup.lift _ ((cl (global_stable P)).comp (torsionZ P p).subtype) (by
    intro f hf
    obtain ⟨Q,_,hQ⟩ := (class_zero P p f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    change cl (global_stable P) f.val = 0
    rw [←hQ,cl_boundary])

def sel : AddSubgroup (torsionH P p) := (sha P).comap (forgetP P p)

theorem local_conditions (f : torsionZ P p) :
    torsionClass P p f ∈ sel P p ↔
      (∃ Q : LocalPoints P ℝ, ∀ σ, act (local_stable P ℝ) σ Q - Q =
        specialize P ℝ (f.val.val (AstraSelmer.resGal (Rat.castHom ℝ) σ))) ∧
      ∀ (q : ℕ) [Fact q.Prime], ∃ Q : LocalPoints P ℚ_[q], ∀ σ,
        act (local_stable P ℚ_[q]) σ Q - Q =
        specialize P ℚ_[q] (f.val.val (AstraSelmer.resGal (Rat.castHom ℚ_[q]) σ)) := by
  exact and_congr (cl_zero_iff (restrictZ P ℝ f.val))
    (forall_congr' fun q => forall_congr' fun _ => cl_zero_iff (restrictZ P ℚ_[q] f.val))

theorem sel_killed (x : sel P p) : p • x = 0 := by
  apply Subtype.ext
  change p • x.val = 0
  obtain ⟨f,hf⟩ := class_surjective P p x.val
  have h : p • f = 0 := Subtype.ext f.property
  rw [←hf, ←map_nsmul, h, map_zero]

abbrev rationalTorsion (W : Affine ℚ) (p : ℕ) := killed W.Point p

scoped instance selModule : Module (ZMod p) (sel P p) :=
  AddCommGroup.zmodModule (sel_killed P p)

scoped instance pointsModule (W : Affine ℚ) (p : ℕ) :
    Module (ZMod p) (rationalTorsion W p) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext x.property)

/-- Explicit literature input. J.-L. Colliot-Thélène and A. N. Skorobogatov,
*Hasse principles from BSD for small Selmer corank*, arXiv:2612.02859v1,
Corollary 1.3(ii), page 6, https://arxiv.org/pdf/2612.02859v1#page=6 .

Write s = dim Sel_p(E) − dim E(ℚ)[p]. The two comparisons of ranks
are expressed by moving dim E(ℚ)[p] to the other side. This avoids
truncated subtraction. Both conclusions of part (ii) are retained.
The premise concerns all primes and all rational elliptic curves. -/
def Corollary13ii : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Affine ℚ), W.IsElliptic →
    Module.rank (ZMod p) (sel (canonical W) p) ≤
      Module.rank (ZMod p) (rationalTorsion W p) + 1 →
    Subsingleton (shaP (canonical W) p) ∧
      Module.rank ℤ W.Point + Module.rank (ZMod p) (rationalTorsion W p) =
        Module.rank (ZMod p) (sel (canonical W) p)

end G5.CTSk
#print axioms G5.CTSk.local_conditions
#print axioms G5.CTSk.sel_killed
#print axioms G5.CTSk.Corollary13ii
