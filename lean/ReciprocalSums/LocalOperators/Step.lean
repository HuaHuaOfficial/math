import ReciprocalSums.LocalOperators.Beam
import ReciprocalSums.SelmerCompanions.JHalf

/-! Diagonal coefficients of a thick lift error.
Scale by one fewer power than its guaranteed annihilator. Terms in all
higher t positions then die before the Galois move, leaving the genuine
nonsplit residual u action. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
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
  rw [←Nat.sub_add_cancel hi,pow_add,mul_smul,hx,smul_zero]

def Shallow (w:ℕ) (x:Slot m D a b n):Prop := ∀i j:ℕ,w<j→x.val i j=0
def Veiled (d:ℕ) (x:Slot m D a b n):Prop := ∀i j:ℕ,(2:ℕ)^depth a b d i • x.val i j=0

variable {w i k:ℕ} {x y:Slot m D a b n}

theorem Shallow.shift (hx:Shallow w x) (ht:a+(b+1)≤h) (hu:a+(n+1)≤h) (g:Γ K) :
    Shallow w (orbit ξ ζ ht hu g x) := by
  intro i j hj
  rw [orbit_apply,wave_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_eq_zero (f:=fun q=>((project ζ g).choose q) •
      act m D g (x.val (i+t) (j+q))) (by
        intro q _
        rw [hx _ _ (by omega),act_zero,smul_zero]),smul_zero]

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

theorem shallow_delta {f:Γ K→Slot m D a b n} (hf:∀g,Shallow w (f g))
    (ht:a+(b+1)≤h) (hu:a+(n+1)≤h) (g t:Γ K) :
    Shallow w (delta (orbit ξ ζ ht hu) f g t) :=
  ((hf g).add ((hf t).shift ht hu g)).sub (hf (g*t))

theorem view_scale (i k j:ℕ) (x:Slot m D a b n) :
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
  simp only [hy,act_zero,smul_zero,Finset.sum_const_zero]

def trim (w i k:ℕ) (x:Slot m D a b n) (hx:Shallow w x)
    (hk:∀j,(2:ℕ)^(k+1) • x.val i j=0) : Beam m D w :=
  ⟨fun s j=>if s=0 then (2:ℕ)^k • x.val i j else 0,by
    constructor
    · intro s j
      dsimp only
      split
      · rw [pow_one,←mul_smul,←pow_succ',hk]
      exact smul_zero _
    intro s j he
    dsimp only
    split
    · rw [hx _ _ (by omega),smul_zero]
    rfl⟩

theorem trim_zero (hx:Shallow w x) (hk:∀j,(2:ℕ)^(k+1) • x.val i j=0) (j:ℕ) :
    (trim w i k x hx hk).val 0 j=(2:ℕ)^k • x.val i j:=by simp [trim]

theorem beam_ext {u v:Beam m D w} (h:∀j,u.val 0 j=v.val 0 j) : u=v := by
  apply Subtype.ext
  funext s j
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact h _
  rw [u.property.2 s j (Or.inl hs),v.property.2 s j (Or.inl hs)]

end ReciprocalSums.DescentCohomology.Repair
end

/-! The actual residual two-cocycle cut from the
diagonal of the lifting defect; it has the same unramified and strict
local conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {w i:ℕ}
theorem extracted (hi:Active a b d i) {x:Slot m D a b n} (hx:Shallow w x)
    (hy:Veiled d x) : ∃u:Beam m D w,
      ∀j,u.val 0 j=(2:ℕ)^depth a b (d+1) i • x.val i j := by
  have hz:∀j,(2:ℕ)^(depth a b (d+1) i+1) • x.val i j=0:=by
    rw [←active_loss hi]
    exact hy i
  exact ⟨trim w i _ x hx hz,trim_zero hx hz⟩

theorem residual (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hm:1+(w+1)≤h)
    (hi:Active a b d i) (hw:w≤n) {c:Γ K→Γ K→Slot m D a b n}
    (hc:Two R (orbit ξ ζ ht hn) c) (hx:∀s t,Shallow w (c s t))
    (hy:∀s t,Veiled d (c s t)) :
    ∃u:Second R (micro m D ξ ζ hm),∀s t j,
      (u.val s t).val 0 j=(2:ℕ)^depth a b (d+1) i • (c s t).val i j := by
  choose u hu using fun s t=>extracted hi (hx s t) (hy s t)
  refine ⟨⟨u,⟨?_,?_,?_,?_⟩⟩,hu⟩
  · intro p
    filter_upwards [hc.near p] with q he
    apply beam_ext
    intro j
    rw [hu,hu,he]
  · intro s hs t hy'
    apply beam_ext
    intro j
    rw [hu,hc.strict s hs t hy']
    exact smul_zero _
  · intro s hs t
    constructor
    · apply beam_ext
      intro j
      rw [hu,(hc.inert s hs t).1]
      exact smul_zero _
    apply beam_ext
    intro j
    rw [hu,(hc.inert s hs t).2]
    exact smul_zero _
  intro s t r
  apply beam_ext
  intro j
  change (u s t).val 0 j+(u (s*t) r).val 0 j=
    (micro m D ξ ζ hm s (u t r)).val 0 j+(u s (t*r)).val 0 j
  rw [hu,hu,hu,active_move hi (hy t r) (hu t r) hw ht hn hm s j,←smul_add,←smul_add]
  exact congrArg (fun x:Slot m D a b n=>(2:ℕ)^depth a b (d+1) i • x.val i j)
    (hc.eqn s t r)

theorem amend (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hm:1+(w+1+7+1)≤h)
    (hi:Active a b d i) (hw:w+1+7≤n) (hl:7≤w) {c:Γ K→Γ K→Slot m D a b n}
    (hc:Two R (orbit ξ ζ ht hn) c) (hx:∀s t,Shallow w (c s t))
    (hy:∀s t,Veiled d (c s t)) {I:Set (Γ K)} {F:K→+*ℚ_[2]}
    (hI:I⊆R.outside) (hF:∀s:Γ ℚ_[2],resGal F s∈R.strict)
    (hd:Drops m D (project ζ) I F n) (ha:Admits R (micro m D ξ ζ hm))
    (he:Euler R (micro m D ξ ζ (by omega:1+(w+1)≤h))) :
    ∃u:Γ K→Beam m D (w+1+7),Block.One R u ∧ ∀s t j,
      (delta (micro m D ξ ζ hm) u s t).val 0 j=
        (2:ℕ)^depth a b (d+1) i • (c s t).val i j := by
  obtain ⟨u,hu⟩:=residual ht hn (by omega:1+(w+1)≤h) hi (by omega) hc hx hy
  obtain ⟨f,hf,heq⟩:=promote hI hF hl hw hd hm ha he u
  refine ⟨f,hf,fun s t j=>?_⟩
  rw [heq]
  exact hu s t j

end ReciprocalSums.DescentCohomology.Repair
end

/-! Simultaneous diagonal correction using honest geometric
division by two. The sections need only preserve zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {w i k:ℕ}
theorem active_delta {f:Γ K→Slot m D a b n} (hf:∀g,Veiled d (f g))
    {u:Γ K→Beam m D w} (hi:Active a b d i)
    (hu:∀g j,(u g).val 0 j=(2:ℕ)^depth a b (d+1) i • (f g).val i j)
    (hw:w≤n) (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hm:1+(w+1)≤h) (g t:Γ K) (j:ℕ) :
    (delta (micro m D ξ ζ hm) u g t).val 0 j=
      (2:ℕ)^depth a b (d+1) i • (delta (orbit ξ ζ ht hn) f g t).val i j := by
  change (u g).val 0 j+(micro m D ξ ζ hm g (u t)).val 0 j-(u (g*t)).val 0 j=
    _ • ((f g).val i j+(orbit ξ ζ ht hn g (f t)).val i j-(f (g*t)).val i j)
  rw [hu,hu,active_move hi (hf t) (hu t) hw ht hn hm g j,smul_sub,smul_add]

section
variable [CharZero K] (hm:m≠0) (hl:m≠1) (hd:D≠0)
include hm hl hd

theorem numerator (k:ℕ) (x:Geom m D) : ∃y:Geom m D,(2:ℕ)^k • y=x := by
  induction k generalizing x with
  | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩:=geometric_half (emb_zero hm) (emb_one hl) (emb_zero hd) x
    obtain ⟨y,hy⟩:=ih t
    exact ⟨y,by rw [pow_succ',mul_smul,hy,two_smul,ht]⟩

theorem division : ∃P:ℕ→Geom m D→Geom m D,(∀k,P k 0=0) ∧
    ∀k x,(2:ℕ)^k • P k x=x := by
  choose p hp using numerator hm hl hd
  exact ⟨fun k x=>if x=0 then 0 else p k x,fun _=>ite_eq_left rfl,fun k x=>by
    dsimp only
    split
    next h=>exact (smul_zero _).trans h.symm
    exact hp k x⟩

theorem raise_rows (a b d n:ℕ) (hw:w≤n) (u:ℕ→Γ K→Beam m D w)
    (hu:∀i,Block.One R (u i)) :
    ∃f:Γ K→Slot m D a b n,
      Block.One R f ∧ (∀g,Shallow w (f g)) ∧ (∀g,Veiled d (f g)) ∧
      ∀i,Active a b d i → i≤b → ∀g j,(u i g).val 0 j=
        (2:ℕ)^depth a b (d+1) i • (f g).val i j := by
  obtain ⟨p,h0,hp⟩:=division hm hl hd
  let y:Γ K→Board m D:=fun g i j=>if Active a b d i ∧ i≤b then
    p (depth a b (d+1) i) ((u i g).val 0 j) else 0
  have hv (g:Γ K) (i j:ℕ) : (2:ℕ)^depth a b d i • y g i j=0:=by
    unfold y
    split
    next hi=>
      rw [active_loss hi.1,pow_succ',mul_smul,hp]
      exact (u i g).property.1 0 j
    exact smul_zero _
  have hw' (g:Γ K) (i j:ℕ) (e:w<j) : y g i j=0:=by
    unfold y
    split
    · rw [(u i g).property.2 _ _ (Or.inr e),h0]
    rfl
  let f:Γ K→Slot m D a b n:=fun g=>⟨y g,fun i j=>pow_raise
    (show depth a b d i≤a from Nat.sub_le _ _) (hv g i j),by
      intro i j e
      rcases e with hi|hj
      · exact ite_eq_right (by omega:¬(Active a b d i ∧ i≤b))
      exact hw' g i j (by omega)⟩
  refine ⟨f,⟨?_,?_,?_⟩,hw',hv,?_⟩
  · apply ReciprocalSums.DescentCohomology.Relative.near
    intro i j s
    filter_upwards [(hu i).near s] with t ht
    change y t i j=y s i j
    unfold y
    rw [ht]
  · intro g hg
    apply Subtype.ext
    funext i j
    change y g i j=0
    unfold y
    rw [(hu i).strict _ hg]
    split
    · exact h0 _
    rfl
  · intro g hg t
    constructor
    · apply Subtype.ext
      funext i j
      change y (g*t) i j=y t i j
      unfold y
      rw [((hu i).coset _ hg t).1]
    apply Subtype.ext
    funext i j
    change y (t*g) i j=y t i j
    unfold y
    rw [((hu i).coset _ hg t).2]
  intro i hi hb g j
  change _=_ • y g i j
  rw [show y g i j=p (depth a b (d+1) i) ((u i g).val 0 j) from ite_eq_left ⟨hi,hb⟩,hp]

end
end ReciprocalSums.DescentCohomology.Repair
end

/-! Eight u places buy one simultaneous diagonal of
T-degree and 2-adic precision. At each step the lower digits of the
chosen seed at the last T position are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]} {w:ℕ}

structure Guard (m D:K) (ξ ζ:Γ K→*Digit h) (R:Window (Γ K))
    (I:Set (Γ K)) (F:K→+*ℚ_[2]) (ht:a+(b+1)≤h) (hu:a+(n+1)≤h) : Prop where
  ha : 0<a
  hi : I⊆R.outside
  hf : ∀s:Γ ℚ_[2],resGal F s∈R.strict
  drop : Drops m D (project ζ) I F n
  full : Admits R (orbit (m:=m) (D:=D) ξ ζ ht hu)
  low : ∀j:ℕ,∀hj:1+(j+1)≤h,Admits R (micro m D ξ ζ hj)
  bound : ∀j:ℕ,∀hj:1+(j+1)≤h,Euler R (micro m D ξ ζ hj)

variable [CharZero K] {ht:a+(b+1)≤h} {hn:a+(n+1)≤h}
  (g:Guard m D ξ ζ R I F ht hn) (hm:m≠0) (hl:m≠1) (hd:D≠0)
include g hm hl hd

theorem raise_digit {c:Γ K→Γ K→Slot m D a b n}
    (hc:Two R (orbit ξ ζ ht hn) c)
    (hx:∀s t,Shallow w (c s t)) (hy:∀s t,Veiled d (c s t))
    (hw:7≤w) (hg:w+1+7≤n) :
    ∃z:Γ K→Slot m D a b n,Block.One R z ∧ (∀s,Shallow (w+1+7) (z s)) ∧
      (∀s,Veiled d (z s)) ∧ ∀s t,Veiled (d+1) ((c-delta (orbit ξ ζ ht hn) z) s t) := by
  have ha:=g.ha
  have hM:1+(w+1+7+1)≤h:=by omega
  have get (i:ℕ) : ∃u:Γ K→Beam m D (w+1+7),Block.One R u ∧
      (Active a b d i → ∀s t j,(delta (micro m D ξ ζ hM) u s t).val 0 j=
        (2:ℕ)^depth a b (d+1) i • (c s t).val i j) := by
    by_cases hi:Active a b d i
    · obtain ⟨u,hu,he⟩:=amend ht hn hM hi hg hw hc hx hy g.hi g.hf g.drop
        (g.low _ hM) (g.bound _ _)
      exact ⟨u,hu,fun _=>he⟩
    exact ⟨0,Block.One.zero _,fun h'=>False.elim (hi h')⟩
  choose u hu using get
  obtain ⟨z,hz,hsh,hv,hz'⟩:=raise_rows hm hl hd a b d n hg u (fun i=>(hu i).1)
  refine ⟨z,hz,hsh,hv,?_⟩
  intro s t i j
  change (2:ℕ)^depth a b (d+1) i • ((c s t).val i j-
      (delta (orbit ξ ζ ht hn) z s t).val i j)=0
  rw [smul_sub,sub_eq_zero]
  by_cases hib:i≤b
  · by_cases hi:Active a b d i
    · exact ((hu i).2 hi s t j).symm.trans
        (active_delta hv hi (hz' i hi hib) hg ht hn hM s t j)
    rw [loss_none hi,hy s t]
    have hf : Veiled d (delta (orbit ξ ζ ht hn) z s t) := by
      intro k q
      rw [delta_apply]
      change (2:ℕ)^depth a b d k • ((z s).val k q+(orbit ξ ζ ht hn s (z t)).val k q-
        (z (s*t)).val k q)=0
      rw [smul_sub,smul_add,hv s,hv (s*t),zero_add,sub_zero,
        ←view_scale,←map_nsmul,orbit_apply,wave_apply]
      apply Finset.sum_eq_zero
      intro e _
      have hk:depth a b d (k+e)≤depth a b d k:=by unfold depth;omega
      have hx':∀r,((2:ℕ)^depth a b d k • z t).val (k+e) (q+r)=0:=fun r=>by
        rw [view_scale]
        exact pow_raise hk (hv t _ _)
      simp only [hx',act_zero,smul_zero,Finset.sum_const_zero]
    exact (hf i j).symm
  have hbi:b < i:=Nat.lt_of_not_ge hib
  rw [(c s t).property.2 i j (Or.inl hbi),
    (delta (orbit ξ ζ ht hn) z s t).property.2 i j (Or.inl hbi)]

theorem advance (hd':0<d) (hs:8*(d+1)≤n+1) {f:Γ K→Slot m D a b n}
    (hf:Block.One R f) (hw:∀s,Shallow (8*d-1) (f s))
    (hv:∀s t,Veiled d (delta (orbit ξ ζ ht hn) f s t)) :
    ∃y:Γ K→Slot m D a b n,Block.One R y ∧ (∀s,Shallow (8*(d+1)-1) (y s)) ∧
      (∀s t,Veiled (d+1) (delta (orbit ξ ζ ht hn) y s t)) ∧
      ∀s j,(2:ℕ)^(a-1) • (y s).val b j=(2:ℕ)^(a-1) • (f s).val b j := by
  obtain ⟨z,hz,hu,hve,hz'⟩:=raise_digit g hm hl hd (Block.One.delta_two g.full hf)
    (shallow_delta hw ht hn) hv (by omega) (by omega)
  refine ⟨f-z,hf.sub hz,fun s=>((hw s).mono (by omega)).sub ((hu s).mono (by omega)),
    by rw [map_sub];exact hz',?_⟩
  intro s j
  change (2:ℕ)^(a-1) • ((f s).val b j-(z s).val b j)=_
  rw [smul_sub,pow_raise (show depth a b d b≤a-1 by unfold depth;omega) (hve s b j),
    sub_zero]

end ReciprocalSums.DescentCohomology.Repair
end
