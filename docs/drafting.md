# Drafting rules from plain English

Optional. A language model can write a first version of a rule. It never decides whether a rule holds: that is always Lean.

## In the editor

**Describe** opens a dialog. The description is sent to `POST /leanllm/translate`, which calls an OpenAI-compatible chat endpoint and can insert the constraint it returns. Every draft is compiled with Lean, and one that Lean refuses is sent back to the model with the reason, at most twice. With an accepted draft the dialog shows what it means for every model, when its form is known ([lean-encoding.md](lean-encoding.md#for-every-model)). That sentence comes from the constraint, not from the model. After the draft is shown, the models listed as `checkers` are asked whether it says what you described, and their doubts appear as warnings (see [Cross-check](#cross-check)). Read the rule all the same, and try it on a model that should fail. The button stays disabled until `GET /leanllm/status` can reach the configured model.

**Explain** reads the rule at the cursor and shows a sentence. It does not use a model.

## Settings

Point the endpoint at vLLM, llama.cpp, or Ollama in `config/config.default.js`:

```javascript
config.rest.components.leanllm.options = {
  llm: {
    backend: 'openai',
    baseUrl: 'http://127.0.0.1:8000/v1', // llama.cpp :8080, Ollama :11434
    model: 'served-model-name',
    apiKey: ''
  }
};
```

`baseUrl` is the `/v1` root. The router posts to `{baseUrl}/chat/completions`. `LLM_BACKEND`, `LLM_BASE_URL`, `LLM_MODEL`, and `LLM_API_KEY` override those fields when they are set. Those are the same names gmebot's router reads.

The server reads the metamodel from the open branch and tells the language model only about concepts that can
occur in the scope (220 of ALC's 497 for `Assurance`, about 19,000 tokens). The model needs a context that
large: choose a narrow scope, or set a larger one.

## Cross-check

`checkers` in the same `llm` settings names the models to ask, for example `['qwen3-coder:30b', 'gemma4:31b']`
(or `LLM_CHECKERS`, comma-separated). Without it the drafting model checks itself. They are asked one after the
other, without the draft's name and comments, which repeat the request. `request` adds fields to every chat
request, such as `{reasoning_effort: 'none'}` to turn reasoning off in Ollama.

Write what the metamodel does not say as notes in the constraint set. They are given to the drafting model and
to the checkers, and are stored and versioned with the rules:

```
constraintset GsnSupport for Assurance
// Note: In SupportedBy, src is the element being supported and dst is what supports it.
```

## For bots (MCP)

With the `leanllm` router mounted, a bot reaches the constraint tools of a project at

```
POST /leanllm/mcp/<owner>+<project>?branch=master[&scope=Concept]      (MCP JSON-RPC)
```

The metamodel, the scope and the existing constraints are read from that project with the caller's access
rights. Nothing is saved.

| Tool | What it does |
| --- | --- |
| `validate_constraint` | Compiles the constraint with Lean |
| `translate_constraint` | Drafts a constraint from a description, compiling every draft |
| `generate_constraint_template` | The same from fixed patterns, without a language model |
| `explain_constraint`, `get_domain_info`, `get_constraint_syntax` | Read-only help |

**A draft is valid only when the Lean compiler accepted it** (`"compiledByLean": true`). The server runs the
compiler; whether the bot remembers to do so does not matter. When Lean refuses a draft, its message goes back
to the language model, at most twice. When Lean is missing or does not finish, the answer says so and is not
"valid". The first rule for a metamodel takes longest, because its types are compiled (about 20 s for ALC's 497
concepts); later ones take well under a second. The compiled types are kept in `lean/.lake/build/drafts`.

**Lean proves what a rule says, not that it says what was asked.** When the bot passes the user's words as
`description`, other models are asked whether the rule says that, and the answer lists their doubts. A doubt is a
warning to show to the user, never a verdict.

The tools are offered only through WebGME's server, at the address above; the package has no API for Node programs
without WebGME.
