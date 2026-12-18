import DotsCrossHBeamDrop

/-! CP1544–1567. Diagonal coefficients of a thick lift error.
Scale by one fewer power than its guaranteed annihilator. Terms in all
higher t positions then die before the Galois move, leaving the genuine
residual u action. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Repair
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsLift.CrossPrime.Triad.Artin DotsLift.CrossPrime.Triad.Relative
open DotsCurve.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}

def depth (a b d i:ℕ):ℕ := a-(d+i-b)
def Active (a b d i:ℕ):Prop := b≤d+i ∧ d+i<b+a

theorem active_loss {i:ℕ} (hi:Active a b d i) :
    depth a b d i=depth a b (d+1) i+1 := by unfold Active depth at *;omega

theorem active_higher {i k:ℕ} (hk:0<k) :
    depth a b d (i+k)≤depth a b (d+1) i := by unfold depth;omega

theorem loss_none {i:ℕ} (hi:¬Active a b d i) :
    depth a b (d+1) i=depth a b d i := by unfold Active depth at *;omega

theorem pow_raise {X:Type} [AddCommGroup X] {i j:ℕ} {x:X} (hi:i≤j)
    (hx:(2:ℕ)^i • x=0) : (2:ℕ)^j • x=0 := by
  rw [←Nat.sub_add_cancel hi,pow_add,mul_smul,hx,nsmul_zero]

def Shallow (w:ℕ) (x:Artin.Slot m D a b n):Prop := ∀i j:ℕ,w<j→x.val i j=0
def Veiled (d:ℕ) (x:Artin.Slot m D a b n):Prop := ∀i j:ℕ,(2:ℕ)^depth a b d i • x.val i j=0

variable {w i k:ℕ} {x y:Artin.Slot m D a b n}

theorem Shallow.shift (hx:Shallow w x) (ht:a+(b+1)≤h) (hu:a+(n+1)≤h) (g:Γ K) :
    Shallow w (orbit ξ ζ ht hu g x) := by
  intro i j hj
  rw [orbit_apply,wave_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_eq_zero (f:=fun q=>((project ζ g).choose q) •
      act m D g (x.val (i+t) (j+q))) (by
        intro q _
        rw [hx _ _ (by omega),act_zero,nsmul_zero]),nsmul_zero]

theorem Shallow.sub (hx:Shallow w x) (hy:Shallow w y) : Shallow w (x-y):=by
  intro s t ht
  change x.val s t-y.val s t=0
  rw [hx _ _ ht,hy _ _ ht,sub_self]

theorem Shallow.add (hx:Shallow w x) (hy:Shallow w y) : Shallow w (x+y):=by
  intro s t ht
  change x.val s t+y.val s t=0
  rw [hx _ _ ht,hy _ _ ht,zero_add]

theorem Shallow.mono {v:ℕ} (hx:Shallow w x) (h:w≤v) : Shallow v x :=
  fun s t ht=>hx s t (lt_of_le_of_lt h ht)

theorem shallow_delta {f:Γ K→Artin.Slot m D a b n} (hf:∀g,Shallow w (f g))
    (ht:a+(b+1)≤h) (hu:a+(n+1)≤h) (g t:Γ K) :
    Shallow w (delta (orbit ξ ζ ht hu) f g t) :=
  ((hf g).add ((hf t).shift ht hu g)).sub (hf (g*t))

theorem view_scale (i k j:ℕ) (x:Artin.Slot m D a b n) :
    ((2:ℕ)^k • x).val i j=(2:ℕ)^k • x.val i j :=
  map_nsmul (view i j) ((2:ℕ)^k) x

theorem active_move {u:Beam m D w} (hi:Active a b d i) (hx:Veiled d x)
    (hu:∀j,u.val 0 j=(2:ℕ)^depth a b (d+1) i • x.val i j)
    (hw:w≤n) (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hm:1+(w+1)≤h) (g:Γ K) (j:ℕ) :
    (micro m D ξ ζ hm g u).val 0 j=
      (2:ℕ)^depth a b (d+1) i • (orbit ξ ζ ht hn g x).val i j := by
  rw [micro_apply,wave_eq g hw (fun i j hj=>u.property.2 i j (Or.inr hj)),
    ←view_scale,←map_nsmul,orbit_apply,wave_apply,wave_apply]
  simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.choose_zero_right,one_smul,Nat.add_zero]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos b))]
  · simp only [Nat.choose_zero_right,one_smul,Nat.add_zero,hu,view_scale]
  intro t _ he
  have hy:∀q,((2:ℕ)^depth a b (d+1) i • x).val (i+t) (j+q)=0:=fun q=>by
    rw [view_scale]
    exact pow_raise (active_higher (Nat.pos_of_ne_zero he)) (hx _ _)
  simp only [hy,act_zero,nsmul_zero,Finset.sum_const_zero]

def trim (w i k:ℕ) (x:Artin.Slot m D a b n) (hx:Shallow w x)
    (hk:∀j,(2:ℕ)^(k+1) • x.val i j=0) : Beam m D w :=
  ⟨fun s j=>if s=0 then (2:ℕ)^k • x.val i j else 0,by
    constructor
    · intro s j
      dsimp only
      split
      · rw [pow_one,←mul_smul,←pow_succ',hk]
      exact nsmul_zero _
    intro s j he
    dsimp only
    split
    · rw [hx _ _ (by omega),nsmul_zero]
    rfl⟩

theorem trim_zero (hx:Shallow w x) (hk:∀j,(2:ℕ)^(k+1) • x.val i j=0) (j:ℕ) :
    (trim w i k x hx hk).val 0 j=(2:ℕ)^k • x.val i j:=by simp [trim]

theorem beam_ext {u v:Beam m D w} (h:∀j,u.val 0 j=v.val 0 j) : u=v := by
  apply Subtype.ext
  funext s j
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact h _
  rw [u.property.2 s j (Or.inl hs),v.property.2 s j (Or.inl hs)]

#print axioms DotsLift.CrossPrime.Triad.Repair.shallow_delta
#print axioms DotsLift.CrossPrime.Triad.Repair.active_move
#print axioms DotsLift.CrossPrime.Triad.Repair.beam_ext
end DotsLift.CrossPrime.Triad.Repair
end
