import Noon

/-
A hand-written certificate for statement forms: a join slice that also joins
a tag and holds its presence column, a cascade `SELECT` with `IN (SELECT …)`,
and `LIMIT -1 OFFSET ?`. Texts are written as strings so the SQL can be read;
the DDL text is not the subject here and is taken from `renderDDL`.
-/
open Noon

namespace Forms

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def names : Names := [[b!"id", b!"entity_id", b!"_scope", b!"project", b!"title", b!"member",
  b!"user", b!"by_project_user", b!"email", b!"starred", b!"comment", b!"body", b!"has_Starred"]]

def schema : Schema := {
  idCol := 0
  entityIdCol := 1
  scopeCol := 2
  tables := [
    { name := 3, kind := .scope, server := false, cols := [⟨4, .text, true, false, false⟩],
      indexes := [] },
    { name := 5, kind := .entity none, server := false,
      cols := [⟨3, .ref 3, true, false, false⟩, ⟨6, .ref 6, true, false, false⟩],
      indexes := [⟨7, true, [3, 6]⟩] },
    { name := 6, kind := .entity none, server := false, cols := [⟨8, .text, true, false, false⟩],
      indexes := [] },
    { name := 10, kind := .entity none, server := false,
      cols := [⟨5, .ref 5, true, false, false⟩, ⟨11, .text, true, false, false⟩],
      indexes := [] },
    { name := 9, kind := .tag 3, server := false, cols := [], indexes := [] }]
  authUser := some 6
  consts := [] }

/-- The viewer is a member of the project. -/
def isMember : NE :=
  .call [.row 0] (.any 5 (.and (.cmp .eq (.col 1 3) (.col 0 0)) (.cmp .eq (.col 1 6) .viewerId)))

def rules : Rules := [
  ⟨3, [⟨.allow, [.read], .viewer, some isMember⟩]⟩,
  ⟨9, [⟨.allow, [.read], .viewer, some isMember⟩]⟩,
  ⟨6, [⟨.allow, [.read], .viewer, some (.cmp .eq (.col 0 0) .viewerId)⟩]⟩]

def s0 : StmtEntry := {
  stmt := .viewer { user := 6, idCol := 0, cols := [0, 8], extra := [], wire := [0, 1] }
  text := b!"SELECT u.id, u.email, s.created_at, s.expires_at FROM noon_sessions AS s JOIN user AS u ON u.id = s.user_id WHERE s.token_hash = ?"
  labels := []
  join := none
  policyOf := [] }

/-- The projects the viewer is a member of that are starred, in the join
form: the policy table drives, the tag is joined to the slice row, and the
tag's own question is asked of the slice row with the policy row before its
own `EXISTS`. -/
def s1 : StmtEntry := {
  stmt := .select {
      projs := [.col 1 0, .col 1 4,
        .present 2 1 1
          (.exist 5 (.and (.cmp (.loc 1 3) .eq (.subj 0)) (.cmp (.loc 1 6) .eq .viewer))) 12]
      source := some ⟨5, some (.p 1)⟩
      joins := [⟨false, 3, .t, 0, 0, 3⟩, ⟨true, 9, .tag 9, 1, 1, 0⟩]
      subj := 1
      locals := [0]
      wheres := [.policy (.cmp (.loc 0 6) .eq .viewer), .pred (.isNull 2 1 true)]
      order := [⟨1, 0, true, false, none⟩]
      limit := none
      offset := none
      wire := [0, 1, 2] }
  text := b!"SELECT t.id, t.title, (tag_starred.entity_id IS NOT NULL AND EXISTS (SELECT 1 FROM member AS p2 WHERE p2.project = t.id AND p2.user = ? LIMIT 1)) AS has_Starred FROM member AS p1 JOIN project AS t ON t.id = p1.project LEFT JOIN starred AS tag_starred ON tag_starred.entity_id = t.id WHERE p1.user = ? AND tag_starred.entity_id IS NOT NULL ORDER BY t.id COLLATE BINARY ASC"
  labels := [.question ⟨9, .read, true⟩, .join]
  join := some ⟨⟨3, .read, false⟩, 7, 6⟩
  policyOf := [] }

/-- The comments below the members of a deleted project. -/
def s2 : StmtEntry := {
  stmt := .select {
      projs := [.col 0 0, .col 0 5, .col 0 11]
      source := some ⟨10, some .t⟩
      joins := []
      subj := 0
      locals := []
      wheres := [.pred (.inSelect 0 5 5 0 (.cmp 0 3 .eq (.bind 0)))]
      order := []
      limit := none
      offset := none
      wire := [] }
  text := b!"SELECT t.id, t.member, t.body FROM comment AS t WHERE t.member IN (SELECT t.id FROM member AS t WHERE t.project = ?)"
  labels := []
  join := none
  policyOf := [] }

def s3 : StmtEntry := {
  stmt := .select {
      projs := [.col 0 0, .col 0 4]
      source := some ⟨3, some .t⟩
      joins := []
      subj := 0
      locals := []
      wheres := []
      order := [⟨0, 0, true, false, none⟩]
      limit := some (.lit (-1))
      offset := some (.bind 0)
      wire := [] }
  text := b!"SELECT t.id, t.title FROM project AS t ORDER BY t.id COLLATE BINARY ASC LIMIT -1 OFFSET ?"
  labels := []
  join := none
  policyOf := [] }

def cert : Certificate := {
  names := names
  schema := schema
  ddl := renderDDL names schema
  rules := rules
  stmts := [[s0, s1, s2, s3]]
  decisions := []
  routes := [⟨b!"/", [0, 1], ⟨[], []⟩⟩]
  rowByRow := [] }

theorem certified : certify cert = true := by decide +kernel
theorem guarantees : Guarantees cert := certify_sound certified

end Forms
